// Lean compiler output
// Module: Lean.Meta.LetToHave
// Imports: public import Lean.Meta.Check public import Lean.ReservedNameAction public import Lean.AddDecl public import Lean.Meta.Transform public import Lean.Util.CollectFVars public import Lean.Util.CollectMVars import Init.Data.Range.Polymorphic.Iterators import Init.While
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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_FVarId_throwUnknown___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_addZetaDeltaFVarId___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_isLetVar___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwUnknownMVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_instantiateTypeLevelParams___redArg(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwAppTypeMismatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwFunctionExpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_LocalContext_mkForall(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_Expr_isSort(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTypeExpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Literal_type(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getZetaDeltaFVarIds___redArg(lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Meta_instBEqEtaStructMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__0 = (const lean_object*)&l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__1 = (const lean_object*)&l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2;
static lean_once_cell_t l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_LetToHave_instInhabitedResult_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instInhabitedResult;
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_whenCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_whenCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.LetToHave"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.visitConst"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateApp!Impl"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "application expected"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.visitLambdaLet.finalize"};
static const lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letToHave"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 3, 170, 90, 194, 179, 10, 17)}};
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__2_value),LEAN_SCALAR_PTR_LITERAL(86, 160, 73, 249, 166, 244, 47, 125)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__4 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "finalize "};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__7 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__8;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__9 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__10;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__11 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__12;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "<not-available>"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__13 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__13_value)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__14 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__14_value)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__15 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__15_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid projection"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nfrom type"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__3;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__15(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__15___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "visit (check := "};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__1;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__3;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__4_value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__5 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "invalid let declaration, term"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "unexpected bound variable "};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "transformed "};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = " `let` expressions into `have` expressions"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "result:"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__5;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "result: (no change)"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "no `let` expressions"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__2 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__3;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__4;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__5;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__8;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__9;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__7___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 3, 170, 90, 194, 179, 10, 17)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__4___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__1 = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letToHave___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letToHave___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_letToHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "let-to-have transformation"};
static const lean_object* l_Lean_Meta_letToHave___closed__0 = (const lean_object*)&l_Lean_Meta_letToHave___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_letToHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LetToHave"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(116, 136, 50, 239, 0, 218, 22, 67)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(245, 192, 30, 32, 60, 3, 161, 57)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(96, 162, 78, 225, 97, 193, 211, 154)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 52, 189, 140, 199, 100, 72, 251)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(57, 119, 103, 45, 179, 255, 212, 36)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(244, 238, 181, 178, 141, 48, 35, 162)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(245, 81, 38, 233, 242, 131, 79, 183)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 23, 142, 14, 29, 68, 13, 149)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(19, 77, 222, 212, 108, 104, 240, 20)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1606831773) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(188, 242, 27, 127, 244, 91, 156, 204)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(19, 47, 215, 48, 43, 169, 21, 43)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(83, 14, 169, 133, 112, 139, 163, 217)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(86, 189, 43, 239, 62, 157, 143, 122)}};
static const lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___lam__0(lean_object* v_x_1_){
_start:
{
if (lean_ptr_tag(v_x_1_) == 8)
{
uint8_t v_nondep_2_; 
v_nondep_2_ = lean_ctor_get_uint8(v_x_1_, sizeof(void*)*4 + 8);
if (v_nondep_2_ == 0)
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
else
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___lam__0___boxed(lean_object* v_x_6_){
_start:
{
uint8_t v_res_7_; lean_object* v_r_8_; 
v_res_7_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___lam__0(v_x_6_);
lean_dec_ref(v_x_6_);
v_r_8_ = lean_box(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet(lean_object* v_e_10_){
_start:
{
lean_object* v___f_11_; lean_object* v___x_12_; 
v___f_11_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___closed__0));
v___x_12_ = lean_find_expr(v___f_11_, v_e_10_);
if (!lean_is_scalar(v___x_12_))
{
uint8_t v___x_14_; 
lean_dec_ref_known(v___x_12_, 1);
v___x_14_ = 1;
return v___x_14_;
}
else
{
uint8_t v___x_13_; 
v___x_13_ = 0;
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet___boxed(lean_object* v_e_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet(v_e_15_);
lean_dec_ref(v_e_15_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip(lean_object* v_e_18_, uint32_t v_maxDepth_19_){
_start:
{
uint8_t v___x_20_; 
v___x_20_ = l_Lean_Expr_hasFVar(v_e_18_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; 
v___x_21_ = l_Lean_Expr_hasExprMVar(v_e_18_);
if (v___x_21_ == 0)
{
uint32_t v___x_22_; uint8_t v___x_23_; 
v___x_22_ = l_Lean_Expr_approxDepth(v_e_18_);
v___x_23_ = lean_uint32_dec_le(v___x_22_, v_maxDepth_19_);
if (v___x_23_ == 0)
{
return v___x_23_;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet(v_e_18_);
if (v___x_24_ == 0)
{
return v___x_23_;
}
else
{
return v___x_21_;
}
}
}
else
{
return v___x_20_;
}
}
else
{
uint8_t v___x_25_; 
v___x_25_ = 0;
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip___boxed(lean_object* v_e_26_, lean_object* v_maxDepth_27_){
_start:
{
uint32_t v_maxDepth_boxed_28_; uint8_t v_res_29_; lean_object* v_r_30_; 
v_maxDepth_boxed_28_ = lean_unbox_uint32(v_maxDepth_27_);
lean_dec(v_maxDepth_27_);
v_res_29_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip(v_e_26_, v_maxDepth_boxed_28_);
lean_dec_ref(v_e_26_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
static lean_object* _init_l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_box(0);
v___x_35_ = ((lean_object*)(l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__1));
v___x_36_ = l_Lean_Expr_const___override(v___x_35_, v___x_34_);
return v___x_36_;
}
}
static lean_object* _init_l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__3(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_37_ = lean_box(0);
v___x_38_ = lean_obj_once(&l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2, &l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2_once, _init_l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2);
v___x_39_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_ctor_set(v___x_39_, 1, v___x_37_);
return v___x_39_;
}
}
static lean_object* _init_l_Lean_Meta_LetToHave_instInhabitedResult_default(void){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_obj_once(&l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__3, &l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__3_once, _init_l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__3);
return v___x_40_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instInhabitedResult(void){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Meta_LetToHave_instInhabitedResult_default;
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___lam__0(lean_object* v_self_42_){
_start:
{
lean_object* v_expr_43_; 
v_expr_43_ = lean_ctor_get(v_self_42_, 0);
lean_inc_ref(v_expr_43_);
return v_expr_43_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___lam__0___boxed(lean_object* v_self_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instCoeResultExpr___lam__0(v_self_44_);
lean_dec_ref(v_self_44_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2___redArg(lean_object* v_a_48_, lean_object* v_b_49_, lean_object* v_x_50_){
_start:
{
if (!lean_is_scalar(v_x_50_))
{
lean_object* v_key_51_; lean_object* v_value_52_; lean_object* v_tail_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_65_; 
v_key_51_ = lean_ctor_get(v_x_50_, 0);
v_value_52_ = lean_ctor_get(v_x_50_, 1);
v_tail_53_ = lean_ctor_get(v_x_50_, 2);
v_isSharedCheck_65_ = !lean_is_exclusive(v_x_50_);
if (v_isSharedCheck_65_ == 0)
{
v___x_55_ = v_x_50_;
v_isShared_56_ = v_isSharedCheck_65_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_tail_53_);
lean_inc(v_value_52_);
lean_inc(v_key_51_);
lean_dec(v_x_50_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_65_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
uint8_t v___x_57_; 
v___x_57_ = l_Lean_ExprStructEq_beq(v_key_51_, v_a_48_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; lean_object* v___x_60_; 
v___x_58_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2___redArg(v_a_48_, v_b_49_, v_tail_53_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 2, v___x_58_);
v___x_60_ = v___x_55_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_key_51_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v_value_52_);
lean_ctor_set(v_reuseFailAlloc_61_, 2, v___x_58_);
v___x_60_ = v_reuseFailAlloc_61_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
return v___x_60_;
}
}
else
{
lean_object* v___x_63_; 
lean_dec(v_value_52_);
lean_dec(v_key_51_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v_b_49_);
lean_ctor_set(v___x_55_, 0, v_a_48_);
v___x_63_ = v___x_55_;
goto v_reusejp_62_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v_a_48_);
lean_ctor_set(v_reuseFailAlloc_64_, 1, v_b_49_);
lean_ctor_set(v_reuseFailAlloc_64_, 2, v_tail_53_);
v___x_63_ = v_reuseFailAlloc_64_;
goto v_reusejp_62_;
}
v_reusejp_62_:
{
return v___x_63_;
}
}
}
}
else
{
lean_dec(v_b_49_);
lean_dec_ref(v_a_48_);
return v_x_50_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_66_, lean_object* v_x_67_){
_start:
{
if (!lean_is_scalar(v_x_67_))
{
lean_object* v_key_68_; lean_object* v_value_69_; lean_object* v_tail_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_93_; 
v_key_68_ = lean_ctor_get(v_x_67_, 0);
v_value_69_ = lean_ctor_get(v_x_67_, 1);
v_tail_70_ = lean_ctor_get(v_x_67_, 2);
v_isSharedCheck_93_ = !lean_is_exclusive(v_x_67_);
if (v_isSharedCheck_93_ == 0)
{
v___x_72_ = v_x_67_;
v_isShared_73_ = v_isSharedCheck_93_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_tail_70_);
lean_inc(v_value_69_);
lean_inc(v_key_68_);
lean_dec(v_x_67_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_93_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v_fold_78_; uint64_t v___x_79_; uint64_t v___x_80_; uint64_t v___x_81_; size_t v___x_82_; size_t v___x_83_; size_t v___x_84_; size_t v___x_85_; size_t v___x_86_; lean_object* v___x_87_; lean_object* v___x_89_; 
v___x_74_ = lean_array_get_size(v_x_66_);
v___x_75_ = l_Lean_ExprStructEq_hash(v_key_68_);
v___x_76_ = 32ULL;
v___x_77_ = lean_uint64_shift_right(v___x_75_, v___x_76_);
v_fold_78_ = lean_uint64_xor(v___x_75_, v___x_77_);
v___x_79_ = 16ULL;
v___x_80_ = lean_uint64_shift_right(v_fold_78_, v___x_79_);
v___x_81_ = lean_uint64_xor(v_fold_78_, v___x_80_);
v___x_82_ = lean_uint64_to_usize(v___x_81_);
v___x_83_ = lean_usize_of_nat(v___x_74_);
v___x_84_ = ((size_t)1ULL);
v___x_85_ = lean_usize_sub(v___x_83_, v___x_84_);
v___x_86_ = lean_usize_land(v___x_82_, v___x_85_);
v___x_87_ = lean_array_uget_borrowed(v_x_66_, v___x_86_);
lean_inc(v___x_87_);
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 2, v___x_87_);
v___x_89_ = v___x_72_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v_key_68_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v_value_69_);
lean_ctor_set(v_reuseFailAlloc_92_, 2, v___x_87_);
v___x_89_ = v_reuseFailAlloc_92_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_90_; 
v___x_90_ = lean_array_uset(v_x_66_, v___x_86_, v___x_89_);
v_x_66_ = v___x_90_;
v_x_67_ = v_tail_70_;
goto _start;
}
}
}
else
{
return v_x_66_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2___redArg(lean_object* v_i_94_, lean_object* v_source_95_, lean_object* v_target_96_){
_start:
{
lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = lean_array_get_size(v_source_95_);
v___x_98_ = lean_nat_dec_lt(v_i_94_, v___x_97_);
if (v___x_98_ == 0)
{
lean_dec_ref(v_source_95_);
lean_dec(v_i_94_);
return v_target_96_;
}
else
{
lean_object* v_xs_99_; lean_object* v_es_100_; lean_object* v___x_101_; lean_object* v_source_102_; lean_object* v_target_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_xs_99_ = lean_ensure_exclusive_array(v_source_95_);
v_es_100_ = lean_array_fget_borrowed(v_xs_99_, v_i_94_);
v___x_101_ = lean_box(0);
v_source_102_ = lean_array_fset_exclusive_no_dec(v_xs_99_, v_i_94_, v___x_101_);
v_target_103_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2_spec__3___redArg(v_target_96_, v_es_100_);
v___x_104_ = lean_unsigned_to_nat(1u);
v___x_105_ = lean_nat_add(v_i_94_, v___x_104_);
lean_dec(v_i_94_);
v_i_94_ = v___x_105_;
v_source_95_ = v_source_102_;
v_target_96_ = v_target_103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1___redArg(lean_object* v_data_107_){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v_nbuckets_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_108_ = lean_array_get_size(v_data_107_);
v___x_109_ = lean_unsigned_to_nat(2u);
v_nbuckets_110_ = lean_nat_mul(v___x_108_, v___x_109_);
v___x_111_ = lean_unsigned_to_nat(0u);
v___x_112_ = lean_box(0);
v___x_113_ = lean_mk_array(v_nbuckets_110_, v___x_112_);
v___x_114_ = lean_array_propagate_mark(v_data_107_, v___x_113_);
v___x_115_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2___redArg(v___x_111_, v_data_107_, v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg(lean_object* v_a_116_, lean_object* v_x_117_){
_start:
{
if (!lean_is_scalar(v_x_117_))
{
lean_object* v_key_119_; lean_object* v_tail_120_; uint8_t v___x_121_; 
v_key_119_ = lean_ctor_get(v_x_117_, 0);
v_tail_120_ = lean_ctor_get(v_x_117_, 2);
v___x_121_ = l_Lean_ExprStructEq_beq(v_key_119_, v_a_116_);
if (v___x_121_ == 0)
{
v_x_117_ = v_tail_120_;
goto _start;
}
else
{
return v___x_121_;
}
}
else
{
uint8_t v___x_118_; 
v___x_118_ = 0;
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg___boxed(lean_object* v_a_123_, lean_object* v_x_124_){
_start:
{
uint8_t v_res_125_; lean_object* v_r_126_; 
v_res_125_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg(v_a_123_, v_x_124_);
lean_dec(v_x_124_);
lean_dec_ref(v_a_123_);
v_r_126_ = lean_box(v_res_125_);
return v_r_126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0___redArg(lean_object* v_m_127_, lean_object* v_a_128_, lean_object* v_b_129_){
_start:
{
lean_object* v_size_130_; lean_object* v_buckets_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_174_; 
v_size_130_ = lean_ctor_get(v_m_127_, 0);
v_buckets_131_ = lean_ctor_get(v_m_127_, 1);
v_isSharedCheck_174_ = !lean_is_exclusive(v_m_127_);
if (v_isSharedCheck_174_ == 0)
{
v___x_133_ = v_m_127_;
v_isShared_134_ = v_isSharedCheck_174_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_buckets_131_);
lean_inc(v_size_130_);
lean_dec(v_m_127_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_174_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v___x_138_; uint64_t v_fold_139_; uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; size_t v___x_143_; size_t v___x_144_; size_t v___x_145_; size_t v___x_146_; size_t v___x_147_; lean_object* v_bkt_148_; uint8_t v___x_149_; 
v___x_135_ = lean_array_get_size(v_buckets_131_);
v___x_136_ = l_Lean_ExprStructEq_hash(v_a_128_);
v___x_137_ = 32ULL;
v___x_138_ = lean_uint64_shift_right(v___x_136_, v___x_137_);
v_fold_139_ = lean_uint64_xor(v___x_136_, v___x_138_);
v___x_140_ = 16ULL;
v___x_141_ = lean_uint64_shift_right(v_fold_139_, v___x_140_);
v___x_142_ = lean_uint64_xor(v_fold_139_, v___x_141_);
v___x_143_ = lean_uint64_to_usize(v___x_142_);
v___x_144_ = lean_usize_of_nat(v___x_135_);
v___x_145_ = ((size_t)1ULL);
v___x_146_ = lean_usize_sub(v___x_144_, v___x_145_);
v___x_147_ = lean_usize_land(v___x_143_, v___x_146_);
v_bkt_148_ = lean_array_uget_borrowed(v_buckets_131_, v___x_147_);
v___x_149_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg(v_a_128_, v_bkt_148_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; lean_object* v_size_x27_151_; lean_object* v___x_152_; lean_object* v_buckets_x27_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_150_ = lean_unsigned_to_nat(1u);
v_size_x27_151_ = lean_nat_add(v_size_130_, v___x_150_);
lean_dec(v_size_130_);
lean_inc(v_bkt_148_);
v___x_152_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_152_, 0, v_a_128_);
lean_ctor_set(v___x_152_, 1, v_b_129_);
lean_ctor_set(v___x_152_, 2, v_bkt_148_);
v_buckets_x27_153_ = lean_array_uset(v_buckets_131_, v___x_147_, v___x_152_);
v___x_154_ = lean_unsigned_to_nat(4u);
v___x_155_ = lean_nat_mul(v_size_x27_151_, v___x_154_);
v___x_156_ = lean_unsigned_to_nat(3u);
v___x_157_ = lean_nat_div(v___x_155_, v___x_156_);
lean_dec(v___x_155_);
v___x_158_ = lean_array_get_size(v_buckets_x27_153_);
v___x_159_ = lean_nat_dec_le(v___x_157_, v___x_158_);
lean_dec(v___x_157_);
if (v___x_159_ == 0)
{
lean_object* v_val_160_; lean_object* v___x_162_; 
v_val_160_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1___redArg(v_buckets_x27_153_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v_val_160_);
lean_ctor_set(v___x_133_, 0, v_size_x27_151_);
v___x_162_ = v___x_133_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_size_x27_151_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_val_160_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
else
{
lean_object* v___x_165_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v_buckets_x27_153_);
lean_ctor_set(v___x_133_, 0, v_size_x27_151_);
v___x_165_ = v___x_133_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_size_x27_151_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_buckets_x27_153_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
}
else
{
lean_object* v___x_167_; lean_object* v_buckets_x27_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_172_; 
lean_inc(v_bkt_148_);
v___x_167_ = lean_box(0);
v_buckets_x27_168_ = lean_array_uset(v_buckets_131_, v___x_147_, v___x_167_);
v___x_169_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2___redArg(v_a_128_, v_b_129_, v_bkt_148_);
v___x_170_ = lean_array_uset(v_buckets_x27_168_, v___x_147_, v___x_169_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v___x_170_);
v___x_172_ = v___x_133_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_size_130_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v___x_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(lean_object* v_r_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v_type_x3f_182_; 
v_type_x3f_182_ = lean_ctor_get(v_r_175_, 1);
if (lean_obj_tag(v_type_x3f_182_) == 1)
{
lean_object* v_val_183_; uint8_t v_tag_184_; 
lean_inc_ref(v_type_x3f_182_);
lean_dec_ref(v_r_175_);
v_val_183_ = lean_ctor_get(v_type_x3f_182_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v_type_x3f_182_, 1);
v_tag_184_ = 0;
struct lean_results_1 _res = {v_val_183_, v_tag_184_};
return _res;
}
else
{
lean_object* v_expr_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_214_; 
v_expr_185_ = lean_ctor_get(v_r_175_, 0);
v_isSharedCheck_214_ = !lean_is_exclusive(v_r_175_);
if (v_isSharedCheck_214_ == 0)
{
lean_object* v_unused_215_; 
v_unused_215_ = lean_ctor_get(v_r_175_, 1);
lean_dec(v_unused_215_);
v___x_187_ = v_r_175_;
v_isShared_188_ = v_isSharedCheck_214_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_expr_185_);
lean_dec(v_r_175_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_214_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; 
lean_inc_ref(v_expr_185_);
v___x_189_ = lean_infer_type(v_expr_185_, v_a_177_, v_a_178_, v_a_179_, v_a_180_);
if (lean_ptr_tag(v___x_189_) == 0)
{
lean_object* v_a_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_213_; 
v_a_190_ = lean_ctor_get(v___x_189_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v___x_189_);
if (v_isSharedCheck_213_ == 0)
{
v___x_192_ = v___x_189_;
v_isShared_193_ = v_isSharedCheck_213_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_a_190_);
lean_dec(v___x_189_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_213_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_195_; 
lean_inc(v_a_190_);
if (v_isShared_193_ == 0)
{
lean_ctor_set_tag(v___x_192_, 1);
v___x_195_ = v___x_192_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_a_190_);
v___x_195_ = v_reuseFailAlloc_212_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_object* v___x_197_; 
lean_inc_ref(v_expr_185_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___x_195_);
v___x_197_ = v___x_187_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_expr_185_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v___x_195_);
v___x_197_ = v_reuseFailAlloc_211_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; lean_object* v_count_199_; lean_object* v_results_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_210_; 
v___x_198_ = lean_st_ref_take(v_a_176_);
v_count_199_ = lean_ctor_get(v___x_198_, 0);
v_results_200_ = lean_ctor_get(v___x_198_, 1);
v_isSharedCheck_210_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_210_ == 0)
{
v___x_202_ = v___x_198_;
v_isShared_203_ = v_isSharedCheck_210_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_results_200_);
lean_inc(v_count_199_);
lean_dec(v___x_198_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_210_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0___redArg(v_results_200_, v_expr_185_, v___x_197_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 1, v___x_204_);
v___x_206_ = v___x_202_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_count_199_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v___x_204_);
v___x_206_ = v_reuseFailAlloc_209_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; uint8_t v_tag_208_; 
v___x_207_ = lean_st_ref_put(v_a_176_, v___x_206_);
v_tag_208_ = 0;
struct lean_results_1 _res = {v_a_190_, v_tag_208_};
return _res;
}
}
}
}
}
}
else
{
lean_del_object(v___x_187_);
lean_dec_ref(v_expr_185_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_189_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_189_);
lean_dec_ref(v___x_189_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg___boxed(lean_object* v_r_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_r_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type(lean_object* v_r_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_r_224_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___boxed(lean_object* v_r_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_){
_start:
{
lean_object* v_res_242_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type(v_r_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_);
v_res_242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_242_, 0, _res.v0);
}
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec(v_a_235_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0(lean_object* v_00_u03b2_243_, lean_object* v_m_244_, lean_object* v_a_245_, lean_object* v_b_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0___redArg(v_m_244_, v_a_245_, v_b_246_);
return v___x_247_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0(lean_object* v_00_u03b2_248_, lean_object* v_a_249_, lean_object* v_x_250_){
_start:
{
uint8_t v___x_251_; 
v___x_251_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___redArg(v_a_249_, v_x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0___boxed(lean_object* v_00_u03b2_252_, lean_object* v_a_253_, lean_object* v_x_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__0(v_00_u03b2_252_, v_a_253_, v_x_254_);
lean_dec(v_x_254_);
lean_dec_ref(v_a_253_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1(lean_object* v_00_u03b2_257_, lean_object* v_data_258_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1___redArg(v_data_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2(lean_object* v_00_u03b2_260_, lean_object* v_a_261_, lean_object* v_b_262_, lean_object* v_x_263_){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__2___redArg(v_a_261_, v_b_262_, v_x_263_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_265_, lean_object* v_i_266_, lean_object* v_source_267_, lean_object* v_target_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2___redArg(v_i_266_, v_source_267_, v_target_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_270_, lean_object* v_x_271_, lean_object* v_x_272_){
_start:
{
lean_object* v___x_273_; 
v___x_273_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0_spec__1_spec__2_spec__3___redArg(v_x_271_, v_x_272_);
return v___x_273_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(lean_object* v_ctx_274_){
_start:
{
uint8_t v___x_275_; 
v___x_275_ = l_List_isEmpty___redArg(v_ctx_274_);
if (v___x_275_ == 0)
{
uint8_t v___x_276_; 
v___x_276_ = 1;
return v___x_276_;
}
else
{
uint8_t v___x_277_; 
v___x_277_ = 0;
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check___boxed(lean_object* v_ctx_278_){
_start:
{
uint8_t v_res_279_; lean_object* v_r_280_; 
v_res_279_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_ctx_278_);
lean_dec(v_ctx_278_);
v_r_280_ = lean_box(v_res_279_);
return v_r_280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_whenCheck(lean_object* v_e_281_, lean_object* v_m_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
uint8_t v___x_290_; 
v___x_290_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_283_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v_tag_293_; 
lean_dec_ref(v_m_282_);
v___x_291_ = lean_box(0);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v_e_281_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
else
{
lean_object* v___x_294_; 
lean_dec_ref(v_e_281_);
lean_inc(v_a_288_);
lean_inc_ref(v_a_287_);
lean_inc(v_a_286_);
lean_inc_ref(v_a_285_);
lean_inc(v_a_284_);
lean_inc(v_a_283_);
v___x_294_ = lean_apply_7(v_m_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_294_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_294_);
lean_dec_ref(v___x_294_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_whenCheck___boxed(lean_object* v_e_295_, lean_object* v_m_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_whenCheck(v_e_295_, v_m_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
lean_dec(v_a_302_);
lean_dec_ref(v_a_301_);
lean_dec(v_a_300_);
lean_dec_ref(v_a_299_);
lean_dec(v_a_298_);
lean_dec(v_a_297_);
return v_res_304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___redArg(lean_object* v_fvars_305_, lean_object* v_m_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___x_313_; 
lean_inc(v_a_311_);
lean_inc_ref(v_a_310_);
lean_inc(v_a_309_);
lean_inc_ref(v_a_308_);
lean_inc(v_a_307_);
v___x_313_ = lean_apply_7(v_m_306_, v_fvars_305_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_313_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_313_);
lean_dec_ref(v___x_313_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___redArg___boxed(lean_object* v_fvars_314_, lean_object* v_m_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___redArg(v_fvars_314_, v_m_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_);
v_res_322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_322_, 0, _res.v0);
}
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
return v_res_322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars(lean_object* v_00_u03b1_323_, lean_object* v_fvars_324_, lean_object* v_m_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v___x_333_; 
lean_inc(v_a_331_);
lean_inc_ref(v_a_330_);
lean_inc(v_a_329_);
lean_inc_ref(v_a_328_);
lean_inc(v_a_327_);
v___x_333_ = lean_apply_7(v_m_325_, v_fvars_324_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_333_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_333_);
lean_dec_ref(v___x_333_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___boxed(lean_object* v_00_u03b1_334_, lean_object* v_fvars_335_, lean_object* v_m_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars(v_00_u03b1_334_, v_fvars_335_, v_m_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
lean_dec(v_a_338_);
lean_dec(v_a_337_);
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg(lean_object* v_a_345_){
_start:
{
lean_object* v___x_347_; lean_object* v_count_348_; lean_object* v_results_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_361_; 
v___x_347_ = lean_st_ref_take(v_a_345_);
v_count_348_ = lean_ctor_get(v___x_347_, 0);
v_results_349_ = lean_ctor_get(v___x_347_, 1);
v_isSharedCheck_361_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_361_ == 0)
{
v___x_351_ = v___x_347_;
v_isShared_352_ = v_isSharedCheck_361_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_results_349_);
lean_inc(v_count_348_);
lean_dec(v___x_347_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_361_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_353_ = lean_box(0);
v___x_354_ = lean_unsigned_to_nat(1u);
v___x_355_ = lean_nat_add(v_count_348_, v___x_354_);
lean_dec(v_count_348_);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v___x_355_);
v___x_357_ = v___x_351_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_results_349_);
v___x_357_ = v_reuseFailAlloc_360_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; uint8_t v_tag_359_; 
v___x_358_ = lean_st_ref_put(v_a_345_, v___x_357_);
v_tag_359_ = 0;
struct lean_results_1 _res = {v___x_353_, v_tag_359_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg___boxed(lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg(v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v_a_362_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount(lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg(v_a_366_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___boxed(lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount(v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_);
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec(v_a_374_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg(lean_object* v_a_382_, lean_object* v_x_383_){
_start:
{
if (!lean_is_scalar(v_x_383_))
{
lean_object* v_key_385_; lean_object* v_value_386_; lean_object* v_tail_387_; uint8_t v___x_388_; 
v_key_385_ = lean_ctor_get(v_x_383_, 0);
v_value_386_ = lean_ctor_get(v_x_383_, 1);
v_tail_387_ = lean_ctor_get(v_x_383_, 2);
v___x_388_ = l_Lean_ExprStructEq_beq(v_key_385_, v_a_382_);
if (v___x_388_ == 0)
{
v_x_383_ = v_tail_387_;
goto _start;
}
else
{
lean_object* v___x_390_; 
lean_inc(v_value_386_);
v___x_390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_390_, 0, v_value_386_);
return v___x_390_;
}
}
else
{
lean_object* v___x_384_; 
v___x_384_ = lean_box(0);
return v___x_384_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_391_, lean_object* v_x_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg(v_a_391_, v_x_392_);
lean_dec(v_x_392_);
lean_dec_ref(v_a_391_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg(lean_object* v_m_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_buckets_396_; lean_object* v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; uint64_t v_fold_401_; uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v___x_404_; size_t v___x_405_; size_t v___x_406_; size_t v___x_407_; size_t v___x_408_; size_t v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v_buckets_396_ = lean_ctor_get(v_m_394_, 1);
v___x_397_ = lean_array_get_size(v_buckets_396_);
v___x_398_ = l_Lean_ExprStructEq_hash(v_a_395_);
v___x_399_ = 32ULL;
v___x_400_ = lean_uint64_shift_right(v___x_398_, v___x_399_);
v_fold_401_ = lean_uint64_xor(v___x_398_, v___x_400_);
v___x_402_ = 16ULL;
v___x_403_ = lean_uint64_shift_right(v_fold_401_, v___x_402_);
v___x_404_ = lean_uint64_xor(v_fold_401_, v___x_403_);
v___x_405_ = lean_uint64_to_usize(v___x_404_);
v___x_406_ = lean_usize_of_nat(v___x_397_);
v___x_407_ = ((size_t)1ULL);
v___x_408_ = lean_usize_sub(v___x_406_, v___x_407_);
v___x_409_ = lean_usize_land(v___x_405_, v___x_408_);
v___x_410_ = lean_array_uget_borrowed(v_buckets_396_, v___x_409_);
v___x_411_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg(v_a_395_, v___x_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg___boxed(lean_object* v_m_412_, lean_object* v_a_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg(v_m_412_, v_a_413_);
lean_dec_ref(v_a_413_);
lean_dec_ref(v_m_412_);
return v_res_414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg(lean_object* v_e_415_, lean_object* v_a_416_){
_start:
{
lean_object* v___x_418_; lean_object* v_results_419_; lean_object* v___x_420_; uint8_t v_tag_421_; 
v___x_418_ = lean_st_ref_get(v_a_416_);
v_results_419_ = lean_ctor_get(v___x_418_, 1);
lean_inc_ref(v_results_419_);
lean_dec(v___x_418_);
v___x_420_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg(v_results_419_, v_e_415_);
lean_dec_ref(v_results_419_);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg___boxed(lean_object* v_e_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
lean_object* v_res_425_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg(v_e_422_, v_a_423_);
v_res_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_425_, 0, _res.v0);
}
lean_dec(v_a_423_);
lean_dec_ref(v_e_422_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f(lean_object* v_e_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg(v_e_426_, v_a_428_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___boxed(lean_object* v_e_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f(v_e_436_, v_a_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
lean_dec(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_e_436_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0(lean_object* v_00_u03b2_445_, lean_object* v_m_446_, lean_object* v_a_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___redArg(v_m_446_, v_a_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0___boxed(lean_object* v_00_u03b2_449_, lean_object* v_m_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0(v_00_u03b2_449_, v_m_450_, v_a_451_);
lean_dec_ref(v_a_451_);
lean_dec_ref(v_m_450_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0(lean_object* v_00_u03b2_453_, lean_object* v_a_454_, lean_object* v_x_455_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___redArg(v_a_454_, v_x_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_457_, lean_object* v_a_458_, lean_object* v_x_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f_spec__0_spec__0(v_00_u03b2_457_, v_a_458_, v_x_459_);
lean_dec(v_x_459_);
lean_dec_ref(v_a_458_);
return v_res_460_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(lean_object* v_e_461_, lean_object* v_m_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
lean_object* v_r_471_; lean_object* v___y_472_; lean_object* v___y_486_; uint8_t v___y_487_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg(v_e_461_, v_a_464_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (lean_obj_tag(v___y_486_) == 1)
{
lean_object* v_val_488_; uint8_t v_tag_489_; 
lean_dec_ref(v_m_462_);
lean_dec_ref(v_e_461_);
v_val_488_ = lean_ctor_get(v___y_486_, 0);
lean_inc(v_val_488_);
lean_dec_ref_known(v___y_486_, 1);
v_tag_489_ = 0;
struct lean_results_1 _res = {v_val_488_, v_tag_489_};
return _res;
}
else
{
uint32_t v___x_490_; uint8_t v___x_491_; 
lean_dec(v___y_486_);
v___x_490_ = 2;
v___x_491_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip(v_e_461_, v___x_490_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; 
lean_inc(v_a_468_);
lean_inc_ref(v_a_467_);
lean_inc(v_a_466_);
lean_inc_ref(v_a_465_);
lean_inc(v_a_464_);
lean_inc(v_a_463_);
v___x_492_ = lean_apply_7(v_m_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, lean_box(0));
if (lean_ptr_tag(v___x_492_) == 0)
{
lean_object* v_a_493_; 
v_a_493_ = lean_ctor_get(v___x_492_, 0);
lean_inc(v_a_493_);
lean_dec_ref_known(v___x_492_, 1);
v_r_471_ = v_a_493_;
v___y_472_ = v_a_464_;
goto v___jp_470_;
}
else
{
lean_dec_ref(v_e_461_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_492_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_492_);
lean_dec_ref(v___x_492_);
return _res;
}
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; 
lean_dec_ref(v_m_462_);
v___x_494_ = lean_box(0);
lean_inc_ref(v_e_461_);
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v_e_461_);
lean_ctor_set(v___x_495_, 1, v___x_494_);
v_r_471_ = v___x_495_;
v___y_472_ = v_a_464_;
goto v___jp_470_;
}
}
v___jp_470_:
{
lean_object* v___x_473_; lean_object* v_count_474_; lean_object* v_results_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_485_; 
v___x_473_ = lean_st_ref_take(v___y_472_);
v_count_474_ = lean_ctor_get(v___x_473_, 0);
v_results_475_ = lean_ctor_get(v___x_473_, 1);
v_isSharedCheck_485_ = !lean_is_exclusive(v___x_473_);
if (v_isSharedCheck_485_ == 0)
{
v___x_477_ = v___x_473_;
v_isShared_478_ = v_isSharedCheck_485_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_results_475_);
lean_inc(v_count_474_);
lean_dec(v___x_473_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_485_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___x_479_; lean_object* v___x_481_; 
lean_inc_ref(v_r_471_);
v___x_479_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0___redArg(v_results_475_, v_e_461_, v_r_471_);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 1, v___x_479_);
v___x_481_ = v___x_477_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_count_474_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v___x_479_);
v___x_481_ = v_reuseFailAlloc_484_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
lean_object* v___x_482_; uint8_t v_tag_483_; 
v___x_482_ = lean_st_ref_put(v___y_472_, v___x_481_);
v_tag_483_ = 0;
struct lean_results_1 _res = {v_r_471_, v_tag_483_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache___boxed(lean_object* v_e_496_, lean_object* v_m_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
lean_object* v_res_505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(v_e_496_, v_m_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
lean_dec(v_a_499_);
lean_dec(v_a_498_);
return v_res_505_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg(lean_object* v_e_506_, lean_object* v_a_507_){
_start:
{
uint8_t v___x_509_; 
v___x_509_ = l_Lean_Expr_hasLooseBVars(v_e_506_);
if (v___x_509_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCache_x3f___redArg(v_e_506_, v_a_507_);
}
else
{
lean_object* v___x_512_; uint8_t v_tag_513_; 
v___x_512_ = lean_box(0);
v_tag_513_ = 0;
struct lean_results_1 _res = {v___x_512_, v_tag_513_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg___boxed(lean_object* v_e_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
lean_object* v_res_517_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg(v_e_514_, v_a_515_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
lean_dec(v_a_515_);
lean_dec_ref(v_e_514_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f(lean_object* v_e_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg(v_e_518_, v_a_520_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___boxed(lean_object* v_e_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f(v_e_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec(v_a_529_);
lean_dec_ref(v_e_528_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg(lean_object* v_e_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v___x_542_; lean_object* v___y_543_; uint8_t v___y_544_; 
v___x_542_ = l_Lean_Expr_fvarId_x21(v_e_537_);
{
struct lean_results_1 _res = l_Lean_FVarId_findDecl_x3f___redArg(v___x_542_, v_a_538_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
if (lean_obj_tag(v___y_543_) == 1)
{
lean_object* v_val_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_555_; 
lean_dec(v___x_542_);
v_val_545_ = lean_ctor_get(v___y_543_, 0);
v_isSharedCheck_555_ = !lean_is_exclusive(v___y_543_);
if (v_isSharedCheck_555_ == 0)
{
v___x_547_ = v___y_543_;
v_isShared_548_ = v_isSharedCheck_555_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_val_545_);
lean_dec(v___y_543_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_555_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_551_; 
v___x_549_ = l_Lean_LocalDecl_type(v_val_545_);
lean_dec(v_val_545_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 0, v___x_549_);
v___x_551_ = v___x_547_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_549_);
v___x_551_ = v_reuseFailAlloc_554_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v___x_552_; uint8_t v_tag_553_; 
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v_e_537_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
v_tag_553_ = 0;
struct lean_results_1 _res = {v___x_552_, v_tag_553_};
return _res;
}
}
}
else
{
lean_dec(v___y_543_);
lean_dec_ref(v_e_537_);
return l_Lean_FVarId_throwUnknown___redArg(v___x_542_, v_a_539_, v_a_540_);
}
}
else
{
uint8_t v_tag_558_; 
lean_dec(v___x_542_);
lean_dec_ref(v_e_537_);
v_tag_558_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_558_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg___boxed(lean_object* v_e_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
lean_object* v_res_564_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg(v_e_559_, v_a_560_, v_a_561_, v_a_562_);
v_res_564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_564_, 0, _res.v0);
}
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
lean_dec_ref(v_a_560_);
return v_res_564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar(lean_object* v_e_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_){
_start:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg(v_e_565_, v_a_566_, v_a_568_, v_a_569_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___boxed(lean_object* v_e_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_){
_start:
{
lean_object* v_res_579_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar(v_e_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_);
v_res_579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_579_, 0, _res.v0);
}
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec_ref(v_a_574_);
return v_res_579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg(lean_object* v_e_580_, lean_object* v___y_581_){
_start:
{
uint8_t v___x_583_; 
v___x_583_ = l_Lean_Expr_hasMVar(v_e_580_);
if (v___x_583_ == 0)
{
uint8_t v_tag_584_; 
v_tag_584_ = 0;
struct lean_results_1 _res = {v_e_580_, v_tag_584_};
return _res;
}
else
{
lean_object* v___x_585_; lean_object* v_mctx_586_; lean_object* v___x_587_; lean_object* v_fst_588_; lean_object* v_snd_589_; lean_object* v___x_590_; lean_object* v_cache_591_; lean_object* v_zetaDeltaFVarIds_592_; lean_object* v_postponed_593_; lean_object* v_diag_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_603_; 
v___x_585_ = lean_st_ref_get(v___y_581_);
v_mctx_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc_ref(v_mctx_586_);
lean_dec(v___x_585_);
v___x_587_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_580_, v_mctx_586_);
v_fst_588_ = lean_ctor_get(v___x_587_, 0);
lean_inc(v_fst_588_);
v_snd_589_ = lean_ctor_get(v___x_587_, 1);
lean_inc(v_snd_589_);
lean_dec_ref(v___x_587_);
v___x_590_ = lean_st_ref_take(v___y_581_);
v_cache_591_ = lean_ctor_get(v___x_590_, 1);
v_zetaDeltaFVarIds_592_ = lean_ctor_get(v___x_590_, 2);
v_postponed_593_ = lean_ctor_get(v___x_590_, 3);
v_diag_594_ = lean_ctor_get(v___x_590_, 4);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_603_ == 0)
{
lean_object* v_unused_604_; 
v_unused_604_ = lean_ctor_get(v___x_590_, 0);
lean_dec(v_unused_604_);
v___x_596_ = v___x_590_;
v_isShared_597_ = v_isSharedCheck_603_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_diag_594_);
lean_inc(v_postponed_593_);
lean_inc(v_zetaDeltaFVarIds_592_);
lean_inc(v_cache_591_);
lean_dec(v___x_590_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_603_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_599_; 
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 0, v_snd_589_);
v___x_599_ = v___x_596_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_snd_589_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_cache_591_);
lean_ctor_set(v_reuseFailAlloc_602_, 2, v_zetaDeltaFVarIds_592_);
lean_ctor_set(v_reuseFailAlloc_602_, 3, v_postponed_593_);
lean_ctor_set(v_reuseFailAlloc_602_, 4, v_diag_594_);
v___x_599_ = v_reuseFailAlloc_602_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
lean_object* v___x_600_; uint8_t v_tag_601_; 
v___x_600_ = lean_st_ref_put(v___y_581_, v___x_599_);
v_tag_601_ = 0;
struct lean_results_1 _res = {v_fst_588_, v_tag_601_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg___boxed(lean_object* v_e_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v_res_608_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg(v_e_605_, v___y_606_);
v_res_608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_608_, 0, _res.v0);
}
lean_dec(v___y_606_);
return v_res_608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1(lean_object* v_e_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg(v_e_609_, v___y_613_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___boxed(lean_object* v_e_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v_res_627_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1(v_e_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
v_res_627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_627_, 0, _res.v0);
}
lean_dec(v___y_625_);
lean_dec_ref(v___y_624_);
lean_dec(v___y_623_);
lean_dec_ref(v___y_622_);
lean_dec(v___y_621_);
lean_dec(v___y_620_);
return v_res_627_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg(lean_object* v_k_628_, lean_object* v_t_629_){
_start:
{
if (!lean_is_scalar(v_t_629_))
{
lean_object* v_k_630_; lean_object* v_l_631_; lean_object* v_r_632_; uint8_t v___x_633_; 
v_k_630_ = lean_ctor_get(v_t_629_, 1);
v_l_631_ = lean_ctor_get(v_t_629_, 3);
v_r_632_ = lean_ctor_get(v_t_629_, 4);
v___x_633_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_628_, v_k_630_);
switch(v___x_633_)
{
case 0:
{
v_t_629_ = v_l_631_;
goto _start;
}
case 1:
{
uint8_t v___x_635_; 
v___x_635_ = 1;
return v___x_635_;
}
case 2:
{
v_t_629_ = v_r_632_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_637_; 
v___x_637_ = 0;
return v___x_637_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg___boxed(lean_object* v_k_638_, lean_object* v_t_639_){
_start:
{
uint8_t v_res_640_; lean_object* v_r_641_; 
v_res_640_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg(v_k_638_, v_t_639_);
lean_dec(v_t_639_);
lean_dec(v_k_638_);
v_r_641_ = lean_box(v_res_640_);
return v_r_641_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg(lean_object* v_as_642_, size_t v_sz_643_, size_t v_i_644_, lean_object* v_b_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
lean_object* v_a_652_; uint8_t v___x_657_; 
v___x_657_ = lean_usize_dec_lt(v_i_644_, v_sz_643_);
if (v___x_657_ == 0)
{
uint8_t v_tag_658_; 
v_tag_658_ = 0;
struct lean_results_1 _res = {v_b_645_, v_tag_658_};
return _res;
}
else
{
lean_object* v_fst_659_; lean_object* v_snd_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_688_; 
v_fst_659_ = lean_ctor_get(v_b_645_, 0);
v_snd_660_ = lean_ctor_get(v_b_645_, 1);
v_isSharedCheck_688_ = !lean_is_exclusive(v_b_645_);
if (v_isSharedCheck_688_ == 0)
{
v___x_662_ = v_b_645_;
v_isShared_663_ = v_isSharedCheck_688_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_snd_660_);
lean_inc(v_fst_659_);
lean_dec(v_b_645_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_688_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v_a_664_; uint8_t v___x_665_; 
v_a_664_ = lean_array_uget_borrowed(v_as_642_, v_i_644_);
v___x_665_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg(v_a_664_, v_fst_659_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_678_; uint8_t v___y_679_; 
lean_inc_n(v_a_664_, 2);
v___x_666_ = l_Lean_FVarIdSet_insert(v_fst_659_, v_a_664_);
{
struct lean_results_1 _res = l_Lean_FVarId_isLetVar___redArg(v_a_664_, v___x_665_, v___y_646_, v___y_648_, v___y_649_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
if (v___y_679_ == 0)
{
uint8_t v___x_680_; 
v___x_680_ = lean_unbox(v___y_678_);
lean_dec(v___y_678_);
if (v___x_680_ == 0)
{
v___y_668_ = v___y_646_;
v___y_669_ = v___y_648_;
v___y_670_ = v___y_649_;
goto v___jp_667_;
}
else
{
lean_object* v___y_681_; uint8_t v___y_682_; 
lean_inc(v_a_664_);
{
struct lean_results_1 _res = l_Lean_Meta_addZetaDeltaFVarId___redArg(v_a_664_, v___y_647_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
lean_dec(v___y_681_);
v___y_668_ = v___y_646_;
v___y_669_ = v___y_648_;
v___y_670_ = v___y_649_;
goto v___jp_667_;
}
else
{
uint8_t v_tag_683_; 
lean_dec(v___x_666_);
lean_del_object(v___x_662_);
lean_dec(v_snd_660_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_683_};
return _res;
}
}
}
else
{
uint8_t v_tag_684_; 
lean_dec(v___x_666_);
lean_del_object(v___x_662_);
lean_dec(v_snd_660_);
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_678_, v_tag_684_};
return _res;
}
v___jp_667_:
{
lean_object* v___y_671_; uint8_t v___y_672_; 
lean_inc(v_a_664_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_a_664_, v___y_668_, v___y_669_, v___y_670_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
if (v___y_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_675_; 
v___x_673_ = lean_array_push(v_snd_660_, v___y_671_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 1, v___x_673_);
lean_ctor_set(v___x_662_, 0, v___x_666_);
v___x_675_ = v___x_662_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_666_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v___x_673_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
v_a_652_ = v___x_675_;
goto v___jp_651_;
}
}
else
{
uint8_t v_tag_677_; 
lean_dec(v___x_666_);
lean_del_object(v___x_662_);
lean_dec(v_snd_660_);
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_671_, v_tag_677_};
return _res;
}
}
}
else
{
lean_object* v___x_686_; 
if (v_isShared_663_ == 0)
{
v___x_686_ = v___x_662_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v_fst_659_);
lean_ctor_set(v_reuseFailAlloc_687_, 1, v_snd_660_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
v_a_652_ = v___x_686_;
goto v___jp_651_;
}
}
}
}
v___jp_651_:
{
size_t v___x_653_; size_t v___x_654_; 
v___x_653_ = ((size_t)1ULL);
v___x_654_ = lean_usize_add(v_i_644_, v___x_653_);
v_i_644_ = v___x_654_;
v_b_645_ = v_a_652_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg___boxed(lean_object* v_as_689_, lean_object* v_sz_690_, lean_object* v_i_691_, lean_object* v_b_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
size_t v_sz_boxed_698_; size_t v_i_boxed_699_; lean_object* v_res_700_; 
v_sz_boxed_698_ = lean_unbox_usize(v_sz_690_);
lean_dec(v_sz_690_);
v_i_boxed_699_ = lean_unbox_usize(v_i_691_);
lean_dec(v_i_691_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg(v_as_689_, v_sz_boxed_698_, v_i_boxed_699_, v_b_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v_res_700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_700_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec_ref(v_as_689_);
return v_res_700_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_703_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__0));
v___x_704_ = lean_box(1);
v___x_705_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_704_, v___x_703_);
return v___x_705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg(lean_object* v_a_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_fst_714_; lean_object* v_snd_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_755_; 
v_fst_714_ = lean_ctor_get(v_a_706_, 0);
v_snd_715_ = lean_ctor_get(v_a_706_, 1);
v_isSharedCheck_755_ = !lean_is_exclusive(v_a_706_);
if (v_isSharedCheck_755_ == 0)
{
v___x_717_ = v_a_706_;
v_isShared_718_ = v_isSharedCheck_755_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_snd_715_);
lean_inc(v_fst_714_);
lean_dec(v_a_706_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_755_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_719_ = lean_array_get_size(v_snd_715_);
v___x_720_ = lean_unsigned_to_nat(0u);
v___x_721_ = lean_nat_dec_eq(v___x_719_, v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___y_726_; uint8_t v___y_727_; 
v___x_722_ = l_Lean_instInhabitedExpr;
v___x_723_ = lean_unsigned_to_nat(1u);
v___x_724_ = lean_nat_sub(v___x_719_, v___x_723_);
v___x_725_ = lean_array_get_borrowed(v___x_722_, v_snd_715_, v___x_724_);
lean_dec(v___x_724_);
lean_inc(v___x_725_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__1___redArg(v___x_725_, v___y_710_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
if (v___y_727_ == 0)
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v_fvarIds_730_; lean_object* v___x_731_; lean_object* v___x_733_; 
v___x_728_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___closed__1);
v___x_729_ = l_Lean_collectFVars(v___x_728_, v___y_726_);
v_fvarIds_730_ = lean_ctor_get(v___x_729_, 2);
lean_inc_ref(v_fvarIds_730_);
lean_dec_ref(v___x_729_);
v___x_731_ = lean_array_pop(v_snd_715_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 1, v___x_731_);
v___x_733_ = v___x_717_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_fst_714_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v___x_731_);
v___x_733_ = v_reuseFailAlloc_749_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
size_t v_sz_734_; size_t v___x_735_; lean_object* v___y_736_; uint8_t v___y_737_; 
v_sz_734_ = lean_array_size(v_fvarIds_730_);
v___x_735_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg(v_fvarIds_730_, v_sz_734_, v___x_735_, v___x_733_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
lean_dec_ref(v_fvarIds_730_);
if (v___y_737_ == 0)
{
lean_object* v_fst_738_; lean_object* v_snd_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_748_; 
v_fst_738_ = lean_ctor_get(v___y_736_, 0);
v_snd_739_ = lean_ctor_get(v___y_736_, 1);
v_isSharedCheck_748_ = !lean_is_exclusive(v___y_736_);
if (v_isSharedCheck_748_ == 0)
{
v___x_741_ = v___y_736_;
v_isShared_742_ = v_isSharedCheck_748_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_snd_739_);
lean_inc(v_fst_738_);
lean_dec(v___y_736_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_748_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_744_; 
if (v_isShared_742_ == 0)
{
v___x_744_ = v___x_741_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_fst_738_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_snd_739_);
v___x_744_ = v_reuseFailAlloc_747_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
v_a_706_ = v___x_744_;
goto _start;
}
}
}
else
{
struct lean_results_1 _res = {v___y_736_, v___y_737_};
return _res;
}
}
}
else
{
uint8_t v_tag_750_; 
lean_del_object(v___x_717_);
lean_dec(v_snd_715_);
lean_dec(v_fst_714_);
v_tag_750_ = 1;
struct lean_results_1 _res = {v___y_726_, v_tag_750_};
return _res;
}
}
else
{
lean_object* v___x_752_; 
if (v_isShared_718_ == 0)
{
v___x_752_ = v___x_717_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_fst_714_);
lean_ctor_set(v_reuseFailAlloc_754_, 1, v_snd_715_);
v___x_752_ = v_reuseFailAlloc_754_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
uint8_t v_tag_753_; 
v_tag_753_ = 0;
struct lean_results_1 _res = {v___x_752_, v_tag_753_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg___boxed(lean_object* v_a_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v_res_764_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg(v_a_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
v_res_764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_764_, 0, _res.v0);
}
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec(v___y_757_);
return v_res_764_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr(lean_object* v_e_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
lean_object* v_visited_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v_worklist_776_; lean_object* v___x_777_; lean_object* v___y_778_; uint8_t v___y_779_; 
v_visited_773_ = lean_box(1);
v___x_774_ = lean_unsigned_to_nat(1u);
v___x_775_ = lean_mk_empty_array_with_capacity(v___x_774_);
v_worklist_776_ = lean_array_push(v___x_775_, v_e_765_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v_visited_773_);
lean_ctor_set(v___x_777_, 1, v_worklist_776_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg(v___x_777_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_object* v___x_780_; uint8_t v_tag_781_; 
lean_dec(v___y_778_);
v___x_780_ = lean_box(0);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_781_};
return _res;
}
else
{
uint8_t v_tag_782_; 
v_tag_782_ = 1;
struct lean_results_1 _res = {v___y_778_, v_tag_782_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr___boxed(lean_object* v_e_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_){
_start:
{
lean_object* v_res_791_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr(v_e_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
v_res_791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_791_, 0, _res.v0);
}
lean_dec(v_a_789_);
lean_dec_ref(v_a_788_);
lean_dec(v_a_787_);
lean_dec_ref(v_a_786_);
lean_dec(v_a_785_);
lean_dec(v_a_784_);
return v_res_791_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0(lean_object* v_00_u03b2_792_, lean_object* v_k_793_, lean_object* v_t_794_){
_start:
{
uint8_t v___x_795_; 
v___x_795_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg(v_k_793_, v_t_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___boxed(lean_object* v_00_u03b2_796_, lean_object* v_k_797_, lean_object* v_t_798_){
_start:
{
uint8_t v_res_799_; lean_object* v_r_800_; 
v_res_799_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0(v_00_u03b2_796_, v_k_797_, v_t_798_);
lean_dec(v_t_798_);
lean_dec(v_k_797_);
v_r_800_ = lean_box(v_res_799_);
return v_r_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2(lean_object* v_as_801_, size_t v_sz_802_, size_t v_i_803_, lean_object* v_b_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___redArg(v_as_801_, v_sz_802_, v_i_803_, v_b_804_, v___y_807_, v___y_808_, v___y_809_, v___y_810_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2___boxed(lean_object* v_as_814_, lean_object* v_sz_815_, lean_object* v_i_816_, lean_object* v_b_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
size_t v_sz_boxed_825_; size_t v_i_boxed_826_; lean_object* v_res_827_; 
v_sz_boxed_825_ = lean_unbox_usize(v_sz_815_);
lean_dec(v_sz_815_);
v_i_boxed_826_ = lean_unbox_usize(v_i_816_);
lean_dec(v_i_816_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__2(v_as_814_, v_sz_boxed_825_, v_i_boxed_826_, v_b_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v_as_814_);
return v_res_827_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3(lean_object* v_inst_828_, lean_object* v_a_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___redArg(v_a_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3___boxed(lean_object* v_inst_839_, lean_object* v_a_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__3(v_inst_839_, v_a_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
v_res_848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_848_, 0, _res.v0);
}
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec(v___y_841_);
return v_res_848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg(lean_object* v_mvarId_849_, lean_object* v___y_850_){
_start:
{
lean_object* v___x_852_; lean_object* v_mctx_853_; lean_object* v___x_854_; uint8_t v_tag_855_; 
v___x_852_ = lean_st_ref_get(v___y_850_);
v_mctx_853_ = lean_ctor_get(v___x_852_, 0);
lean_inc_ref(v_mctx_853_);
lean_dec(v___x_852_);
v___x_854_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_853_, v_mvarId_849_);
lean_dec_ref(v_mctx_853_);
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg___boxed(lean_object* v_mvarId_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg(v_mvarId_856_, v___y_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec(v_mvarId_856_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0(lean_object* v_mvarId_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg(v_mvarId_860_, v___y_864_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___boxed(lean_object* v_mvarId_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
lean_object* v_res_878_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0(v_mvarId_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
v_res_878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_878_, 0, _res.v0);
}
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec(v___y_871_);
lean_dec(v_mvarId_870_);
return v_res_878_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__2(lean_object* v_a_879_, lean_object* v_as_880_, size_t v_sz_881_, size_t v_i_882_, lean_object* v_b_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v_a_892_; uint8_t v___x_897_; 
v___x_897_ = lean_usize_dec_lt(v_i_882_, v_sz_881_);
if (v___x_897_ == 0)
{
uint8_t v_tag_898_; 
v_tag_898_ = 0;
struct lean_results_1 _res = {v_b_883_, v_tag_898_};
return _res;
}
else
{
lean_object* v_array_899_; lean_object* v_start_900_; lean_object* v_stop_901_; uint8_t v___x_902_; 
v_array_899_ = lean_ctor_get(v_b_883_, 0);
v_start_900_ = lean_ctor_get(v_b_883_, 1);
v_stop_901_ = lean_ctor_get(v_b_883_, 2);
v___x_902_ = lean_nat_dec_lt(v_start_900_, v_stop_901_);
if (v___x_902_ == 0)
{
uint8_t v_tag_903_; 
v_tag_903_ = 0;
struct lean_results_1 _res = {v_b_883_, v_tag_903_};
return _res;
}
else
{
lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_921_; 
lean_inc(v_stop_901_);
lean_inc(v_start_900_);
lean_inc_ref(v_array_899_);
v_isSharedCheck_921_ = !lean_is_exclusive(v_b_883_);
if (v_isSharedCheck_921_ == 0)
{
lean_object* v_unused_922_; lean_object* v_unused_923_; lean_object* v_unused_924_; 
v_unused_922_ = lean_ctor_get(v_b_883_, 2);
lean_dec(v_unused_922_);
v_unused_923_ = lean_ctor_get(v_b_883_, 1);
lean_dec(v_unused_923_);
v_unused_924_ = lean_ctor_get(v_b_883_, 0);
lean_dec(v_unused_924_);
v___x_905_ = v_b_883_;
v_isShared_906_ = v_isSharedCheck_921_;
goto v_resetjp_904_;
}
else
{
lean_dec(v_b_883_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_921_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v_lctx_907_; lean_object* v___x_908_; lean_object* v_a_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_913_; 
v_lctx_907_ = lean_ctor_get(v_a_879_, 1);
v___x_908_ = lean_array_fget(v_array_899_, v_start_900_);
v_a_909_ = lean_array_uget_borrowed(v_as_880_, v_i_882_);
v___x_910_ = lean_unsigned_to_nat(1u);
v___x_911_ = lean_nat_add(v_start_900_, v___x_910_);
lean_dec(v_start_900_);
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 1, v___x_911_);
v___x_913_ = v___x_905_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_array_899_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v___x_911_);
lean_ctor_set(v_reuseFailAlloc_920_, 2, v_stop_901_);
v___x_913_ = v_reuseFailAlloc_920_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v___x_914_; uint8_t v___x_915_; uint8_t v___x_916_; 
v___x_914_ = l_Lean_LocalContext_getFVar_x21(v_lctx_907_, v_a_909_);
v___x_915_ = 0;
v___x_916_ = l_Lean_LocalDecl_isLet(v___x_914_, v___x_915_);
lean_dec_ref(v___x_914_);
if (v___x_916_ == 0)
{
lean_dec(v___x_908_);
v_a_892_ = v___x_913_;
goto v___jp_891_;
}
else
{
lean_object* v___y_917_; uint8_t v___y_918_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr(v___x_908_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
lean_dec(v___y_917_);
v_a_892_ = v___x_913_;
goto v___jp_891_;
}
else
{
uint8_t v_tag_919_; 
lean_dec_ref(v___x_913_);
v_tag_919_ = 1;
struct lean_results_1 _res = {v___y_917_, v_tag_919_};
return _res;
}
}
}
}
}
}
v___jp_891_:
{
size_t v___x_893_; size_t v___x_894_; 
v___x_893_ = ((size_t)1ULL);
v___x_894_ = lean_usize_add(v_i_882_, v___x_893_);
v_i_882_ = v___x_894_;
v_b_883_ = v_a_892_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__2___boxed(lean_object* v_a_925_, lean_object* v_as_926_, lean_object* v_sz_927_, lean_object* v_i_928_, lean_object* v_b_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
size_t v_sz_boxed_937_; size_t v_i_boxed_938_; lean_object* v_res_939_; 
v_sz_boxed_937_ = lean_unbox_usize(v_sz_927_);
lean_dec(v_sz_927_);
v_i_boxed_938_ = lean_unbox_usize(v_i_928_);
lean_dec(v_i_928_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__2(v_a_925_, v_as_926_, v_sz_boxed_937_, v_i_boxed_938_, v_b_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
lean_dec(v___y_930_);
lean_dec_ref(v_as_926_);
lean_dec_ref(v_a_925_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg(lean_object* v_as_940_, lean_object* v___y_941_){
_start:
{
if (!lean_is_scalar(v_as_940_))
{
lean_object* v_head_945_; lean_object* v_tail_946_; lean_object* v___y_947_; uint8_t v___y_948_; 
v_head_945_ = lean_ctor_get(v_as_940_, 0);
lean_inc(v_head_945_);
v_tail_946_ = lean_ctor_get(v_as_940_, 1);
lean_inc(v_tail_946_);
lean_dec_ref_known(v_as_940_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_addZetaDeltaFVarId___redArg(v_head_945_, v___y_941_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_dec(v___y_947_);
v_as_940_ = v_tail_946_;
goto _start;
}
else
{
lean_dec(v_tail_946_);
struct lean_results_1 _res = {v___y_947_, v___y_948_};
return _res;
}
}
else
{
lean_object* v___x_943_; uint8_t v_tag_944_; 
v___x_943_ = lean_box(0);
v_tag_944_ = 0;
struct lean_results_1 _res = {v___x_943_, v_tag_944_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg___boxed(lean_object* v_as_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
lean_object* v_res_954_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg(v_as_951_, v___y_952_);
v_res_954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_954_, 0, _res.v0);
}
lean_dec(v___y_952_);
return v_res_954_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar(lean_object* v_mvarId_955_, lean_object* v_args_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
lean_object* v___y_964_; uint8_t v___y_965_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__0___redArg(v_mvarId_955_, v_a_960_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (lean_obj_tag(v___y_964_) == 1)
{
lean_object* v_val_966_; lean_object* v_fvars_967_; lean_object* v_mvarIdPending_968_; lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v___x_971_; 
v_val_966_ = lean_ctor_get(v___y_964_, 0);
lean_inc(v_val_966_);
lean_dec_ref_known(v___y_964_, 1);
v_fvars_967_ = lean_ctor_get(v_val_966_, 0);
lean_inc_ref(v_fvars_967_);
v_mvarIdPending_968_ = lean_ctor_get(v_val_966_, 1);
lean_inc(v_mvarIdPending_968_);
lean_dec(v_val_966_);
v___x_969_ = lean_array_get_size(v_fvars_967_);
v___x_970_ = lean_array_get_size(v_args_956_);
v___x_971_ = lean_nat_dec_le(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
lean_object* v___y_972_; uint8_t v___y_973_; 
lean_dec(v_mvarIdPending_968_);
lean_dec_ref(v_fvars_967_);
lean_dec_ref(v_args_956_);
lean_inc(v_a_957_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg(v_a_957_, v_a_960_);
v___y_972_ = _res.v0;
v___y_973_ = _res.v1;
}
if (v___y_973_ == 0)
{
lean_object* v___x_974_; uint8_t v_tag_975_; 
lean_dec(v___y_972_);
v___x_974_ = lean_box(0);
v_tag_975_ = 0;
struct lean_results_1 _res = {v___x_974_, v_tag_975_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_972_, v___y_973_};
return _res;
}
}
else
{
lean_object* v___y_976_; uint8_t v___y_977_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarIdPending_968_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
lean_object* v___x_978_; lean_object* v___x_979_; size_t v_sz_980_; size_t v___x_981_; lean_object* v___y_982_; uint8_t v___y_983_; 
v___x_978_ = lean_unsigned_to_nat(0u);
v___x_979_ = l_Array_toSubarray___redArg(v_args_956_, v___x_978_, v___x_970_);
v_sz_980_ = lean_array_size(v_fvars_967_);
v___x_981_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__2(v___y_976_, v_fvars_967_, v_sz_980_, v___x_981_, v___x_979_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_982_ = _res.v0;
v___y_983_ = _res.v1;
}
lean_dec_ref(v_fvars_967_);
lean_dec(v___y_976_);
if (v___y_983_ == 0)
{
lean_object* v___x_984_; uint8_t v_tag_985_; 
lean_dec(v___y_982_);
v___x_984_ = lean_box(0);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
else
{
uint8_t v_tag_986_; 
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_982_, v_tag_986_};
return _res;
}
}
else
{
uint8_t v_tag_987_; 
lean_dec_ref(v_fvars_967_);
lean_dec_ref(v_args_956_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_976_, v_tag_987_};
return _res;
}
}
}
else
{
lean_object* v___x_988_; uint8_t v_tag_989_; 
lean_dec(v___y_964_);
lean_dec_ref(v_args_956_);
v___x_988_ = lean_box(0);
v_tag_989_ = 0;
struct lean_results_1 _res = {v___x_988_, v_tag_989_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar___boxed(lean_object* v_mvarId_990_, lean_object* v_args_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
lean_object* v_res_999_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar(v_mvarId_990_, v_args_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_);
v_res_999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_999_, 0, _res.v0);
}
lean_dec(v_a_997_);
lean_dec_ref(v_a_996_);
lean_dec(v_a_995_);
lean_dec_ref(v_a_994_);
lean_dec(v_a_993_);
lean_dec(v_a_992_);
lean_dec(v_mvarId_990_);
return v_res_999_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1(lean_object* v_as_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
return l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___redArg(v_as_1000_, v___y_1004_);
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1___boxed(lean_object* v_as_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v_res_1018_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar_spec__1(v_as_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
v_res_1018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1018_, 0, _res.v0);
}
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
lean_dec(v___y_1012_);
lean_dec(v___y_1011_);
return v_res_1018_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar(lean_object* v_e_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v___x_1029_; lean_object* v___y_1030_; uint8_t v___y_1031_; 
v___x_1029_ = l_Lean_Expr_mvarId_x21(v_e_1021_);
{
struct lean_results_1 _res = l_Lean_MVarId_findDecl_x3f___redArg(v___x_1029_, v_a_1025_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
if (v___y_1031_ == 0)
{
if (lean_obj_tag(v___y_1030_) == 1)
{
lean_object* v_val_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1048_; 
v_val_1032_ = lean_ctor_get(v___y_1030_, 0);
v_isSharedCheck_1048_ = !lean_is_exclusive(v___y_1030_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1034_ = v___y_1030_;
v_isShared_1035_ = v_isSharedCheck_1048_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_val_1032_);
lean_dec(v___y_1030_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1048_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
uint8_t v___x_1043_; 
v___x_1043_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_1022_);
if (v___x_1043_ == 0)
{
lean_dec(v___x_1029_);
goto v___jp_1036_;
}
else
{
lean_object* v___x_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
v___x_1044_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar(v___x_1029_, v___x_1044_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
lean_dec(v___x_1029_);
if (v___y_1046_ == 0)
{
lean_dec(v___y_1045_);
goto v___jp_1036_;
}
else
{
uint8_t v_tag_1047_; 
lean_del_object(v___x_1034_);
lean_dec(v_val_1032_);
lean_dec_ref(v_e_1021_);
v_tag_1047_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1047_};
return _res;
}
}
v___jp_1036_:
{
lean_object* v_type_1037_; lean_object* v___x_1039_; 
v_type_1037_ = lean_ctor_get(v_val_1032_, 2);
lean_inc_ref(v_type_1037_);
lean_dec(v_val_1032_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 0, v_type_1037_);
v___x_1039_ = v___x_1034_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_type_1037_);
v___x_1039_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
lean_object* v___x_1040_; uint8_t v_tag_1041_; 
v___x_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1040_, 0, v_e_1021_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
v_tag_1041_ = 0;
struct lean_results_1 _res = {v___x_1040_, v_tag_1041_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1030_);
lean_dec_ref(v_e_1021_);
return l_Lean_Meta_throwUnknownMVar___redArg(v___x_1029_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_);
}
}
else
{
uint8_t v_tag_1051_; 
lean_dec(v___x_1029_);
lean_dec_ref(v_e_1021_);
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___y_1030_, v_tag_1051_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___boxed(lean_object* v_e_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar(v_e_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec(v_a_1053_);
return v_res_1060_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_instMonadEIO___redArg();
return v___x_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1(lean_object* v_msg_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v_toApplicative_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1139_; 
v___x_1074_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__0);
v___x_1075_ = l_StateRefT_x27_instMonad___redArg(v___x_1074_);
v_toApplicative_1076_ = lean_ctor_get(v___x_1075_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v___x_1075_);
if (v_isSharedCheck_1139_ == 0)
{
lean_object* v_unused_1140_; 
v_unused_1140_ = lean_ctor_get(v___x_1075_, 1);
lean_dec(v_unused_1140_);
v___x_1078_ = v___x_1075_;
v_isShared_1079_ = v_isSharedCheck_1139_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_toApplicative_1076_);
lean_dec(v___x_1075_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1139_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v_toFunctor_1080_; lean_object* v_toSeq_1081_; lean_object* v_toSeqLeft_1082_; lean_object* v_toSeqRight_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1137_; 
v_toFunctor_1080_ = lean_ctor_get(v_toApplicative_1076_, 0);
v_toSeq_1081_ = lean_ctor_get(v_toApplicative_1076_, 2);
v_toSeqLeft_1082_ = lean_ctor_get(v_toApplicative_1076_, 3);
v_toSeqRight_1083_ = lean_ctor_get(v_toApplicative_1076_, 4);
v_isSharedCheck_1137_ = !lean_is_exclusive(v_toApplicative_1076_);
if (v_isSharedCheck_1137_ == 0)
{
lean_object* v_unused_1138_; 
v_unused_1138_ = lean_ctor_get(v_toApplicative_1076_, 1);
lean_dec(v_unused_1138_);
v___x_1085_ = v_toApplicative_1076_;
v_isShared_1086_ = v_isSharedCheck_1137_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_toSeqRight_1083_);
lean_inc(v_toSeqLeft_1082_);
lean_inc(v_toSeq_1081_);
lean_inc(v_toFunctor_1080_);
lean_dec(v_toApplicative_1076_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1137_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___f_1087_; lean_object* v___f_1088_; lean_object* v___f_1089_; lean_object* v___f_1090_; lean_object* v___x_1091_; lean_object* v___f_1092_; lean_object* v___f_1093_; lean_object* v___f_1094_; lean_object* v___x_1096_; 
v___f_1087_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__1));
v___f_1088_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1080_);
v___f_1089_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1089_, 0, v_toFunctor_1080_);
v___f_1090_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1090_, 0, v_toFunctor_1080_);
v___x_1091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___f_1089_);
lean_ctor_set(v___x_1091_, 1, v___f_1090_);
v___f_1092_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1092_, 0, v_toSeqRight_1083_);
v___f_1093_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1093_, 0, v_toSeqLeft_1082_);
v___f_1094_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1094_, 0, v_toSeq_1081_);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 4, v___f_1092_);
lean_ctor_set(v___x_1085_, 3, v___f_1093_);
lean_ctor_set(v___x_1085_, 2, v___f_1094_);
lean_ctor_set(v___x_1085_, 1, v___f_1087_);
lean_ctor_set(v___x_1085_, 0, v___x_1091_);
v___x_1096_ = v___x_1085_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v___x_1091_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v___f_1087_);
lean_ctor_set(v_reuseFailAlloc_1136_, 2, v___f_1094_);
lean_ctor_set(v_reuseFailAlloc_1136_, 3, v___f_1093_);
lean_ctor_set(v_reuseFailAlloc_1136_, 4, v___f_1092_);
v___x_1096_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___x_1098_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 1, v___f_1088_);
lean_ctor_set(v___x_1078_, 0, v___x_1096_);
v___x_1098_ = v___x_1078_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v___x_1096_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v___f_1088_);
v___x_1098_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_object* v___x_1099_; lean_object* v_toApplicative_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1133_; 
v___x_1099_ = l_StateRefT_x27_instMonad___redArg(v___x_1098_);
v_toApplicative_1100_ = lean_ctor_get(v___x_1099_, 0);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1099_);
if (v_isSharedCheck_1133_ == 0)
{
lean_object* v_unused_1134_; 
v_unused_1134_ = lean_ctor_get(v___x_1099_, 1);
lean_dec(v_unused_1134_);
v___x_1102_ = v___x_1099_;
v_isShared_1103_ = v_isSharedCheck_1133_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_toApplicative_1100_);
lean_dec(v___x_1099_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1133_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
lean_object* v_toFunctor_1104_; lean_object* v_toSeq_1105_; lean_object* v_toSeqLeft_1106_; lean_object* v_toSeqRight_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1131_; 
v_toFunctor_1104_ = lean_ctor_get(v_toApplicative_1100_, 0);
v_toSeq_1105_ = lean_ctor_get(v_toApplicative_1100_, 2);
v_toSeqLeft_1106_ = lean_ctor_get(v_toApplicative_1100_, 3);
v_toSeqRight_1107_ = lean_ctor_get(v_toApplicative_1100_, 4);
v_isSharedCheck_1131_ = !lean_is_exclusive(v_toApplicative_1100_);
if (v_isSharedCheck_1131_ == 0)
{
lean_object* v_unused_1132_; 
v_unused_1132_ = lean_ctor_get(v_toApplicative_1100_, 1);
lean_dec(v_unused_1132_);
v___x_1109_ = v_toApplicative_1100_;
v_isShared_1110_ = v_isSharedCheck_1131_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_toSeqRight_1107_);
lean_inc(v_toSeqLeft_1106_);
lean_inc(v_toSeq_1105_);
lean_inc(v_toFunctor_1104_);
lean_dec(v_toApplicative_1100_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1131_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v___f_1111_; lean_object* v___f_1112_; lean_object* v___f_1113_; lean_object* v___f_1114_; lean_object* v___x_1115_; lean_object* v___f_1116_; lean_object* v___f_1117_; lean_object* v___f_1118_; lean_object* v___x_1120_; 
v___f_1111_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__3));
v___f_1112_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1104_);
v___f_1113_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1113_, 0, v_toFunctor_1104_);
v___f_1114_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1114_, 0, v_toFunctor_1104_);
v___x_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___f_1113_);
lean_ctor_set(v___x_1115_, 1, v___f_1114_);
v___f_1116_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1116_, 0, v_toSeqRight_1107_);
v___f_1117_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1117_, 0, v_toSeqLeft_1106_);
v___f_1118_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1118_, 0, v_toSeq_1105_);
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 4, v___f_1116_);
lean_ctor_set(v___x_1109_, 3, v___f_1117_);
lean_ctor_set(v___x_1109_, 2, v___f_1118_);
lean_ctor_set(v___x_1109_, 1, v___f_1111_);
lean_ctor_set(v___x_1109_, 0, v___x_1115_);
v___x_1120_ = v___x_1109_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v___x_1115_);
lean_ctor_set(v_reuseFailAlloc_1130_, 1, v___f_1111_);
lean_ctor_set(v_reuseFailAlloc_1130_, 2, v___f_1118_);
lean_ctor_set(v_reuseFailAlloc_1130_, 3, v___f_1117_);
lean_ctor_set(v_reuseFailAlloc_1130_, 4, v___f_1116_);
v___x_1120_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
lean_object* v___x_1122_; 
if (v_isShared_1103_ == 0)
{
lean_ctor_set(v___x_1102_, 1, v___f_1112_);
lean_ctor_set(v___x_1102_, 0, v___x_1120_);
v___x_1122_ = v___x_1102_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v___f_1112_);
v___x_1122_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___f_1126_; lean_object* v___x_1105__overap_1127_; lean_object* v___x_1128_; 
v___x_1123_ = l_StateRefT_x27_instMonad___redArg(v___x_1122_);
v___x_1124_ = l_Lean_Meta_LetToHave_instInhabitedResult_default;
v___x_1125_ = l_instInhabitedOfMonad___redArg(v___x_1123_, v___x_1124_);
v___f_1126_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1126_, 0, v___x_1125_);
v___x_1105__overap_1127_ = lean_panic_fn_borrowed(v___f_1126_, v_msg_1066_);
lean_dec_ref(v___f_1126_);
lean_inc(v___y_1072_);
lean_inc_ref(v___y_1071_);
lean_inc(v___y_1070_);
lean_inc_ref(v___y_1069_);
lean_inc(v___y_1068_);
lean_inc(v___y_1067_);
v___x_1128_ = lean_apply_7(v___x_1105__overap_1127_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1128_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1128_);
lean_dec_ref(v___x_1128_);
return _res;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1___boxed(lean_object* v_msg_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v_res_1149_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1(v_msg_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v_res_1149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1149_, 0, _res.v0);
}
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec(v___y_1142_);
return v_res_1149_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1150_; 
v___x_1150_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1150_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_1152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
return v___x_1152_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1153_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1154_ = lean_unsigned_to_nat(0u);
v___x_1155_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v___x_1154_);
lean_ctor_set(v___x_1155_, 2, v___x_1154_);
lean_ctor_set(v___x_1155_, 3, v___x_1154_);
lean_ctor_set(v___x_1155_, 4, v___x_1153_);
lean_ctor_set(v___x_1155_, 5, v___x_1153_);
lean_ctor_set(v___x_1155_, 6, v___x_1153_);
lean_ctor_set(v___x_1155_, 7, v___x_1153_);
lean_ctor_set(v___x_1155_, 8, v___x_1153_);
lean_ctor_set(v___x_1155_, 9, v___x_1153_);
lean_ctor_set(v___x_1155_, 10, v___x_1153_);
return v___x_1155_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1156_ = lean_unsigned_to_nat(32u);
v___x_1157_ = lean_mk_empty_array_with_capacity(v___x_1156_);
v___x_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
return v___x_1158_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1159_ = ((size_t)5ULL);
v___x_1160_ = lean_unsigned_to_nat(0u);
v___x_1161_ = lean_unsigned_to_nat(32u);
v___x_1162_ = lean_mk_empty_array_with_capacity(v___x_1161_);
v___x_1163_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_1164_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
lean_ctor_set(v___x_1164_, 1, v___x_1162_);
lean_ctor_set(v___x_1164_, 2, v___x_1160_);
lean_ctor_set(v___x_1164_, 3, v___x_1160_);
lean_ctor_set_usize(v___x_1164_, 4, v___x_1159_);
return v___x_1164_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1165_ = lean_box(1);
v___x_1166_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_1167_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1168_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v___x_1166_);
lean_ctor_set(v___x_1168_, 2, v___x_1165_);
return v___x_1168_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_1171_ = l_Lean_stringToMessageData(v___x_1170_);
return v___x_1171_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1173_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_1174_ = l_Lean_stringToMessageData(v___x_1173_);
return v___x_1174_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1176_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_1177_ = l_Lean_stringToMessageData(v___x_1176_);
return v___x_1177_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1179_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_1180_ = l_Lean_stringToMessageData(v___x_1179_);
return v___x_1180_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_1183_ = l_Lean_stringToMessageData(v___x_1182_);
return v___x_1183_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_1186_ = l_Lean_stringToMessageData(v___x_1185_);
return v___x_1186_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_1189_ = l_Lean_stringToMessageData(v___x_1188_);
return v___x_1189_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_1192_ = l_Lean_stringToMessageData(v___x_1191_);
return v___x_1192_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__22));
v___x_1195_ = l_Lean_stringToMessageData(v___x_1194_);
return v___x_1195_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__24));
v___x_1198_ = l_Lean_stringToMessageData(v___x_1197_);
return v___x_1198_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__26));
v___x_1201_ = l_Lean_stringToMessageData(v___x_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_1202_, lean_object* v_declHint_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v_env_1208_; uint8_t v___x_1209_; 
v___x_1206_ = lean_box(0);
v___x_1207_ = lean_st_ref_get(v___y_1204_);
v_env_1208_ = lean_ctor_get(v___x_1207_, 0);
lean_inc_ref(v_env_1208_);
lean_dec(v___x_1207_);
v___x_1209_ = l_Lean_Name_isAnonymous(v_declHint_1203_);
if (v___x_1209_ == 0)
{
uint8_t v_isExporting_1210_; 
v_isExporting_1210_ = lean_ctor_get_uint8(v_env_1208_, sizeof(void*)*13);
if (v_isExporting_1210_ == 0)
{
uint8_t v_tag_1211_; 
lean_dec_ref(v_env_1208_);
lean_dec(v_declHint_1203_);
v_tag_1211_ = 0;
struct lean_results_1 _res = {v_msg_1202_, v_tag_1211_};
return _res;
}
else
{
lean_object* v___x_1212_; uint8_t v___x_1213_; 
lean_inc_ref(v_env_1208_);
v___x_1212_ = l_Lean_Environment_setExporting(v_env_1208_, v___x_1209_);
v___x_1213_ = l_Lean_Environment_contains(v___x_1212_, v_declHint_1203_, v_isExporting_1210_);
if (v___x_1213_ == 0)
{
uint8_t v_tag_1214_; 
lean_dec_ref(v___x_1212_);
lean_dec_ref(v_env_1208_);
lean_dec(v_declHint_1203_);
v_tag_1214_ = 0;
struct lean_results_1 _res = {v_msg_1202_, v_tag_1214_};
return _res;
}
else
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v_c_1220_; lean_object* v___x_1221_; 
v___x_1215_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2);
v___x_1216_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_1217_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1212_);
v___x_1218_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1212_);
lean_ctor_set(v___x_1218_, 1, v___x_1215_);
lean_ctor_set(v___x_1218_, 2, v___x_1216_);
lean_ctor_set(v___x_1218_, 3, v___x_1217_);
lean_inc(v_declHint_1203_);
v___x_1219_ = l_Lean_MessageData_ofConstName(v_declHint_1203_, v___x_1209_);
v_c_1220_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1220_, 0, v___x_1218_);
lean_ctor_set(v_c_1220_, 1, v___x_1219_);
v___x_1221_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1212_, v_declHint_1203_);
lean_dec_ref(v___x_1212_);
if (!lean_is_scalar(v___x_1221_))
{
lean_object* v_val_1229_; lean_object* v___x_1230_; lean_object* v_modules_1231_; lean_object* v_moduleNames_1232_; lean_object* v_mod_1233_; uint8_t v___x_1246_; 
v_val_1229_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_val_1229_);
lean_dec_ref_known(v___x_1221_, 1);
v___x_1230_ = l_Lean_Environment_header(v_env_1208_);
lean_dec_ref(v_env_1208_);
v_modules_1231_ = lean_ctor_get(v___x_1230_, 3);
lean_inc_ref(v_modules_1231_);
v_moduleNames_1232_ = lean_ctor_get(v___x_1230_, 4);
lean_inc_ref(v_moduleNames_1232_);
lean_dec_ref(v___x_1230_);
v_mod_1233_ = lean_array_get(v___x_1206_, v_moduleNames_1232_, v_val_1229_);
lean_dec_ref(v_moduleNames_1232_);
v___x_1246_ = l_Lean_isPrivateName(v_declHint_1203_);
lean_dec(v_declHint_1203_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = lean_array_get_size(v_modules_1231_);
v___x_1248_ = lean_nat_dec_lt(v_val_1229_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_dec_ref(v_modules_1231_);
lean_dec(v_val_1229_);
goto v___jp_1234_;
}
else
{
lean_object* v___x_1249_; lean_object* v_toImport_1250_; uint8_t v_isExported_1251_; 
v___x_1249_ = lean_array_fget(v_modules_1231_, v_val_1229_);
lean_dec(v_val_1229_);
lean_dec_ref(v_modules_1231_);
v_toImport_1250_ = lean_ctor_get(v___x_1249_, 0);
lean_inc_ref(v_toImport_1250_);
lean_dec(v___x_1249_);
v_isExported_1251_ = lean_ctor_get_uint8(v_toImport_1250_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1250_);
if (v_isExported_1251_ == 0)
{
goto v___jp_1234_;
}
else
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v_tag_1265_; 
v___x_1252_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_1253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1252_);
lean_ctor_set(v___x_1253_, 1, v_c_1220_);
v___x_1254_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_1255_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1253_);
lean_ctor_set(v___x_1255_, 1, v___x_1254_);
v___x_1256_ = l_Lean_MessageData_ofName(v_mod_1233_);
lean_inc_ref(v___x_1256_);
v___x_1257_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1255_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
v___x_1258_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_1259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1257_);
lean_ctor_set(v___x_1259_, 1, v___x_1258_);
v___x_1260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1259_);
lean_ctor_set(v___x_1260_, 1, v___x_1256_);
v___x_1261_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__23);
v___x_1262_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___x_1263_ = l_Lean_MessageData_note(v___x_1262_);
v___x_1264_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1264_, 0, v_msg_1202_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___x_1264_, v_tag_1265_};
return _res;
}
}
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; uint8_t v_tag_1276_; 
lean_dec_ref(v_modules_1231_);
lean_dec(v_val_1229_);
v___x_1266_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1267_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
lean_ctor_set(v___x_1267_, 1, v_c_1220_);
v___x_1268_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__25);
v___x_1269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1267_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
v___x_1270_ = l_Lean_MessageData_ofName(v_mod_1233_);
v___x_1271_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1269_);
lean_ctor_set(v___x_1271_, 1, v___x_1270_);
v___x_1272_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__27);
v___x_1273_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1271_);
lean_ctor_set(v___x_1273_, 1, v___x_1272_);
v___x_1274_ = l_Lean_MessageData_note(v___x_1273_);
v___x_1275_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_msg_1202_);
lean_ctor_set(v___x_1275_, 1, v___x_1274_);
v_tag_1276_ = 0;
struct lean_results_1 _res = {v___x_1275_, v_tag_1276_};
return _res;
}
v___jp_1234_:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; uint8_t v_tag_1245_; 
v___x_1235_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_1236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v_c_1220_);
v___x_1237_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_1238_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1238_, 0, v___x_1236_);
lean_ctor_set(v___x_1238_, 1, v___x_1237_);
v___x_1239_ = l_Lean_MessageData_ofName(v_mod_1233_);
v___x_1240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1238_);
lean_ctor_set(v___x_1240_, 1, v___x_1239_);
v___x_1241_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_1242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1240_);
lean_ctor_set(v___x_1242_, 1, v___x_1241_);
v___x_1243_ = l_Lean_MessageData_note(v___x_1242_);
v___x_1244_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1244_, 0, v_msg_1202_);
lean_ctor_set(v___x_1244_, 1, v___x_1243_);
v_tag_1245_ = 0;
struct lean_results_1 _res = {v___x_1244_, v_tag_1245_};
return _res;
}
}
else
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; uint8_t v_tag_1228_; 
lean_dec_ref(v_env_1208_);
lean_dec(v_declHint_1203_);
v___x_1222_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1222_);
lean_ctor_set(v___x_1223_, 1, v_c_1220_);
v___x_1224_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_1225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1223_);
lean_ctor_set(v___x_1225_, 1, v___x_1224_);
v___x_1226_ = l_Lean_MessageData_note(v___x_1225_);
v___x_1227_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1227_, 0, v_msg_1202_);
lean_ctor_set(v___x_1227_, 1, v___x_1226_);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1227_, v_tag_1228_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1277_; 
lean_dec_ref(v_env_1208_);
lean_dec(v_declHint_1203_);
v_tag_1277_ = 0;
struct lean_results_1 _res = {v_msg_1202_, v_tag_1277_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_1278_, lean_object* v_declHint_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v_res_1282_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1278_, v_declHint_1279_, v___y_1280_);
v_res_1282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1282_, 0, _res.v0);
}
lean_dec(v___y_1280_);
return v_res_1282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_msg_1283_, lean_object* v_declHint_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v___y_1292_; uint8_t v___y_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; uint8_t v_tag_1296_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1283_, v_declHint_1284_, v___y_1290_);
v___y_1292_ = _res.v0;
v___y_1293_ = _res.v1;
}
v___x_1294_ = l_Lean_unknownIdentifierMessageTag;
v___x_1295_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
lean_ctor_set(v___x_1295_, 1, v___y_1292_);
v_tag_1296_ = 0;
struct lean_results_1 _res = {v___x_1295_, v_tag_1296_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_1297_, lean_object* v_declHint_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v_res_1306_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4(v_msg_1297_, v_declHint_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_);
v_res_1306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1306_, 0, _res.v0);
}
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec(v___y_1299_);
return v_res_1306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(lean_object* v_msgData_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v___x_1313_; lean_object* v_env_1314_; uint8_t v___x_1315_; lean_object* v_env_1316_; lean_object* v___x_1317_; lean_object* v_toCold_1318_; lean_object* v_mctx_1319_; lean_object* v_lctx_1320_; lean_object* v_options_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; uint8_t v_tag_1324_; 
v___x_1313_ = lean_st_ref_get(v___y_1311_);
v_env_1314_ = lean_ctor_get(v___x_1313_, 0);
lean_inc_ref(v_env_1314_);
lean_dec(v___x_1313_);
v___x_1315_ = 0;
v_env_1316_ = l_Lean_Environment_setRecordingDeps(v_env_1314_, v___x_1315_);
v___x_1317_ = lean_st_ref_get(v___y_1309_);
v_toCold_1318_ = lean_ctor_get(v___y_1310_, 0);
v_mctx_1319_ = lean_ctor_get(v___x_1317_, 0);
lean_inc_ref(v_mctx_1319_);
lean_dec(v___x_1317_);
v_lctx_1320_ = lean_ctor_get(v___y_1308_, 2);
v_options_1321_ = lean_ctor_get(v_toCold_1318_, 2);
lean_inc_ref(v_options_1321_);
lean_inc_ref(v_lctx_1320_);
v___x_1322_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1322_, 0, v_env_1316_);
lean_ctor_set(v___x_1322_, 1, v_mctx_1319_);
lean_ctor_set(v___x_1322_, 2, v_lctx_1320_);
lean_ctor_set(v___x_1322_, 3, v_options_1321_);
v___x_1323_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1322_);
lean_ctor_set(v___x_1323_, 1, v_msgData_1307_);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1323_, v_tag_1324_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8___boxed(lean_object* v_msgData_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(v_msgData_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
return v_res_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(lean_object* v_msg_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
lean_object* v_ref_1338_; lean_object* v___y_1339_; uint8_t v___y_1340_; lean_object* v___x_1341_; uint8_t v_tag_1342_; 
v_ref_1338_ = lean_ctor_get(v___y_1335_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
lean_inc(v_ref_1338_);
v___x_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1341_, 0, v_ref_1338_);
lean_ctor_set(v___x_1341_, 1, v___y_1339_);
v_tag_1342_ = 1;
struct lean_results_1 _res = {v___x_1341_, v_tag_1342_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_msg_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_){
_start:
{
lean_object* v_res_1349_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
v_res_1349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1349_, 0, _res.v0);
}
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
return v_res_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(lean_object* v_ref_1350_, lean_object* v_msg_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_toCold_1359_; lean_object* v_currRecDepth_1360_; lean_object* v_ref_1361_; uint16_t v_optionFlags_1362_; uint8_t v_suppressElabErrors_1363_; uint8_t v_checkDeprecated_1364_; uint8_t v_isRecordingDeps_1365_; lean_object* v_ref_1366_; lean_object* v___x_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; 
v_toCold_1359_ = lean_ctor_get(v___y_1356_, 0);
v_currRecDepth_1360_ = lean_ctor_get(v___y_1356_, 1);
v_ref_1361_ = lean_ctor_get(v___y_1356_, 2);
v_optionFlags_1362_ = lean_ctor_get_uint16(v___y_1356_, sizeof(void*)*3);
v_suppressElabErrors_1363_ = lean_ctor_get_uint8(v___y_1356_, sizeof(void*)*3 + 2);
v_checkDeprecated_1364_ = lean_ctor_get_uint8(v___y_1356_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1365_ = lean_ctor_get_uint8(v___y_1356_, sizeof(void*)*3 + 4);
v_ref_1366_ = l_Lean_replaceRef(v_ref_1350_, v_ref_1361_);
lean_inc(v_currRecDepth_1360_);
lean_inc_ref(v_toCold_1359_);
v___x_1367_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1367_, 0, v_toCold_1359_);
lean_ctor_set(v___x_1367_, 1, v_currRecDepth_1360_);
lean_ctor_set(v___x_1367_, 2, v_ref_1366_);
lean_ctor_set_uint16(v___x_1367_, sizeof(void*)*3, v_optionFlags_1362_);
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3 + 2, v_suppressElabErrors_1363_);
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3 + 3, v_checkDeprecated_1364_);
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3 + 4, v_isRecordingDeps_1365_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_1351_, v___y_1354_, v___y_1355_, v___x_1367_, v___y_1357_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
lean_dec_ref_known(v___x_1367_, 3);
struct lean_results_1 _res = {v___y_1368_, v___y_1369_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_ref_1370_, lean_object* v_msg_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
lean_object* v_res_1379_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(v_ref_1370_, v_msg_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
v_res_1379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1379_, 0, _res.v0);
}
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec(v___y_1372_);
lean_dec(v_ref_1370_);
return v_res_1379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_ref_1380_, lean_object* v_msg_1381_, lean_object* v_declHint_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v___y_1390_; uint8_t v___y_1391_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4(v_msg_1381_, v_declHint_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(v_ref_1380_, v___y_1390_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_ref_1394_, lean_object* v_msg_1395_, lean_object* v_declHint_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v_res_1404_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg(v_ref_1394_, v_msg_1395_, v_declHint_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v_res_1404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1404_, 0, _res.v0);
}
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec(v_ref_1394_);
return v_res_1404_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1406_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_1407_ = l_Lean_stringToMessageData(v___x_1406_);
return v___x_1407_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_1410_ = l_Lean_stringToMessageData(v___x_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg(lean_object* v_ref_1411_, lean_object* v_constName_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v___x_1420_; uint8_t v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1420_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__1);
v___x_1421_ = 0;
lean_inc(v_constName_1412_);
v___x_1422_ = l_Lean_MessageData_ofConstName(v_constName_1412_, v___x_1421_);
v___x_1423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1420_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___closed__3);
v___x_1425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1423_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg(v_ref_1411_, v___x_1425_, v_constName_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_ref_1428_, lean_object* v_constName_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
lean_object* v_res_1437_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg(v_ref_1428_, v_constName_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
v_res_1437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1437_, 0, _res.v0);
}
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec(v___y_1430_);
lean_dec(v_ref_1428_);
return v_res_1437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg(lean_object* v_constName_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
lean_object* v_ref_1446_; 
v_ref_1446_ = lean_ctor_get(v___y_1443_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg(v_ref_1446_, v_constName_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg(v_constName_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec(v___y_1450_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0(lean_object* v_constName_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v___x_1466_; lean_object* v_env_1467_; uint8_t v___x_1468_; lean_object* v___x_1469_; 
v___x_1466_ = lean_st_ref_get(v___y_1464_);
v_env_1467_ = lean_ctor_get(v___x_1466_, 0);
lean_inc_ref(v_env_1467_);
lean_dec(v___x_1466_);
v___x_1468_ = 0;
v___x_1469_ = l_Lean_Environment_findConstVal_x3f(v_env_1467_, v_constName_1458_, v___x_1468_);
lean_dec_ref(v_env_1467_);
if (!lean_is_scalar(v___x_1469_))
{
lean_object* v_val_1472_; uint8_t v_tag_1473_; 
lean_dec(v_constName_1458_);
v_val_1472_ = lean_ctor_get(v___x_1469_, 0);
lean_inc(v_val_1472_);
lean_dec_ref_known(v___x_1469_, 1);
v_tag_1473_ = 0;
struct lean_results_1 _res = {v_val_1472_, v_tag_1473_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg(v_constName_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0___boxed(lean_object* v_constName_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0(v_constName_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec(v___y_1475_);
return v_res_1482_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1486_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__2));
v___x_1487_ = lean_unsigned_to_nat(35u);
v___x_1488_ = lean_unsigned_to_nat(203u);
v___x_1489_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__1));
v___x_1490_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__0));
v___x_1491_ = l_mkPanicMessageWithDecl(v___x_1490_, v___x_1489_, v___x_1488_, v___x_1487_, v___x_1486_);
return v___x_1491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0(lean_object* v_e_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
if (lean_ptr_tag(v_e_1492_) == 4)
{
lean_object* v_declName_1500_; lean_object* v_us_1501_; lean_object* v___y_1502_; uint8_t v___y_1503_; 
v_declName_1500_ = lean_ctor_get(v_e_1492_, 0);
v_us_1501_ = lean_ctor_get(v_e_1492_, 1);
lean_inc(v_declName_1500_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0(v_declName_1500_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
if (v___y_1503_ == 0)
{
lean_object* v_levelParams_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; 
v_levelParams_1504_ = lean_ctor_get(v___y_1502_, 1);
v___x_1505_ = l_List_lengthTR___redArg(v_levelParams_1504_);
v___x_1506_ = l_List_lengthTR___redArg(v_us_1501_);
v___x_1507_ = lean_nat_dec_eq(v___x_1505_, v___x_1506_);
lean_dec(v___x_1506_);
lean_dec(v___x_1505_);
if (v___x_1507_ == 0)
{
lean_inc(v_us_1501_);
lean_inc(v_declName_1500_);
lean_dec(v___y_1502_);
lean_dec_ref_known(v_e_1492_, 2);
return l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(v_declName_1500_, v_us_1501_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
}
else
{
lean_object* v___y_1510_; uint8_t v___y_1511_; 
lean_inc(v_us_1501_);
{
struct lean_results_1 _res = l_Lean_Core_instantiateTypeLevelParams___redArg(v___y_1502_, v_us_1501_, v___y_1498_);
v___y_1510_ = _res.v0;
v___y_1511_ = _res.v1;
}
if (v___y_1511_ == 0)
{
lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v_tag_1514_; 
v___x_1512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1512_, 0, v___y_1510_);
v___x_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1513_, 0, v_e_1492_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1514_};
return _res;
}
else
{
uint8_t v_tag_1515_; 
lean_dec_ref_known(v_e_1492_, 2);
v_tag_1515_ = 1;
struct lean_results_1 _res = {v___y_1510_, v_tag_1515_};
return _res;
}
}
}
else
{
uint8_t v_tag_1516_; 
lean_dec_ref_known(v_e_1492_, 2);
v_tag_1516_ = 1;
struct lean_results_1 _res = {v___y_1502_, v_tag_1516_};
return _res;
}
}
else
{
lean_object* v___x_1517_; 
lean_dec_ref(v_e_1492_);
v___x_1517_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__3);
return l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1(v___x_1517_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___boxed(lean_object* v_e_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_res_1528_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0(v_e_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v_res_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1528_, 0, _res.v0);
}
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
lean_dec(v___y_1522_);
lean_dec(v___y_1521_);
return v_res_1528_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst(lean_object* v_e_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v___y_1537_; 
lean_inc_ref(v_e_1529_);
v___y_1537_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___boxed), 8, 1);
lean_closure_set(v___y_1537_, 0, v_e_1529_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_whenCheck(v_e_1529_, v___y_1537_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___boxed(lean_object* v_e_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst(v_e_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
lean_dec(v_a_1544_);
lean_dec_ref(v_a_1543_);
lean_dec(v_a_1542_);
lean_dec(v_a_1541_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0(lean_object* v_00_u03b1_1549_, lean_object* v_constName_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg(v_constName_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1560_, lean_object* v_constName_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
lean_object* v_res_1569_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0(v_00_u03b1_1560_, v_constName_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
v_res_1569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1569_, 0, _res.v0);
}
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
lean_dec(v___y_1563_);
lean_dec(v___y_1562_);
return v_res_1569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_1570_, lean_object* v_ref_1571_, lean_object* v_constName_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___redArg(v_ref_1571_, v_constName_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1582_, lean_object* v_ref_1583_, lean_object* v_constName_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2(v_00_u03b1_1582_, v_ref_1583_, v_constName_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec(v_ref_1583_);
return v_res_1592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b1_1593_, lean_object* v_ref_1594_, lean_object* v_msg_1595_, lean_object* v_declHint_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___redArg(v_ref_1594_, v_msg_1595_, v_declHint_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1606_, lean_object* v_ref_1607_, lean_object* v_msg_1608_, lean_object* v_declHint_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_){
_start:
{
lean_object* v_res_1617_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3(v_00_u03b1_1606_, v_ref_1607_, v_msg_1608_, v_declHint_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v_res_1617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1617_, 0, _res.v0);
}
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec(v___y_1610_);
lean_dec(v_ref_1607_);
return v_res_1617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_1618_, lean_object* v_declHint_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1618_, v_declHint_1619_, v___y_1625_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_1629_, lean_object* v_declHint_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v_res_1638_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_1629_, v_declHint_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_);
v_res_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1638_, 0, _res.v0);
}
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v___y_1632_);
lean_dec(v___y_1631_);
return v_res_1638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1639_, lean_object* v_ref_1640_, lean_object* v_msg_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(v_ref_1640_, v_msg_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1651_, lean_object* v_ref_1652_, lean_object* v_msg_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_){
_start:
{
lean_object* v_res_1661_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5(v_00_u03b1_1651_, v_ref_1652_, v_msg_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_);
v_res_1661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1661_, 0, _res.v0);
}
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec_ref(v___y_1656_);
lean_dec(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec(v_ref_1652_);
return v_res_1661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7(lean_object* v_00_u03b1_1662_, lean_object* v_msg_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_1663_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1673_, lean_object* v_msg_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v_res_1682_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7(v_00_u03b1_1673_, v_msg_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v_res_1682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1682_, 0, _res.v0);
}
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec(v___y_1675_);
return v_res_1682_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType(lean_object* v_r_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_){
_start:
{
uint8_t v___x_1691_; 
v___x_1691_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_1684_);
if (v___x_1691_ == 0)
{
uint8_t v_tag_1692_; 
v_tag_1692_ = 0;
struct lean_results_1 _res = {v_r_1683_, v_tag_1692_};
return _res;
}
else
{
lean_object* v___y_1693_; uint8_t v___y_1694_; 
lean_inc_ref(v_r_1683_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_r_1683_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
lean_object* v_expr_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1734_; 
v_expr_1695_ = lean_ctor_get(v_r_1683_, 0);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_r_1683_);
if (v_isSharedCheck_1734_ == 0)
{
lean_object* v_unused_1735_; 
v_unused_1735_ = lean_ctor_get(v_r_1683_, 1);
lean_dec(v_unused_1735_);
v___x_1697_ = v_r_1683_;
v_isShared_1698_ = v_isSharedCheck_1734_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_expr_1695_);
lean_dec(v_r_1683_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1734_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
uint8_t v___x_1699_; 
v___x_1699_ = l_Lean_Expr_isSort(v___y_1693_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; 
v___x_1700_ = lean_whnf(v___y_1693_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_);
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_object* v_a_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1726_; 
v_a_1701_ = lean_ctor_get(v___x_1700_, 0);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1703_ = v___x_1700_;
v_isShared_1704_ = v_isSharedCheck_1726_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_a_1701_);
lean_dec(v___x_1700_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1726_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
if (lean_obj_tag(v_a_1701_) == 3)
{
lean_object* v___x_1706_; 
if (v_isShared_1704_ == 0)
{
lean_ctor_set_tag(v___x_1703_, 1);
v___x_1706_ = v___x_1703_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_a_1701_);
v___x_1706_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
lean_object* v___x_1708_; 
lean_inc_ref(v_expr_1695_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 1, v___x_1706_);
v___x_1708_ = v___x_1697_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_expr_1695_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1709_; lean_object* v_count_1710_; lean_object* v_results_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1721_; 
v___x_1709_ = lean_st_ref_take(v_a_1685_);
v_count_1710_ = lean_ctor_get(v___x_1709_, 0);
v_results_1711_ = lean_ctor_get(v___x_1709_, 1);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1709_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1713_ = v___x_1709_;
v_isShared_1714_ = v_isSharedCheck_1721_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_results_1711_);
lean_inc(v_count_1710_);
lean_dec(v___x_1709_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1721_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1715_; lean_object* v___x_1717_; 
lean_inc_ref(v___x_1708_);
v___x_1715_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type_spec__0___redArg(v_results_1711_, v_expr_1695_, v___x_1708_);
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 1, v___x_1715_);
v___x_1717_ = v___x_1713_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_count_1710_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v___x_1715_);
v___x_1717_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
lean_object* v___x_1718_; uint8_t v_tag_1719_; 
v___x_1718_ = lean_st_ref_put(v_a_1685_, v___x_1717_);
v_tag_1719_ = 0;
struct lean_results_1 _res = {v___x_1708_, v_tag_1719_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_1703_);
lean_dec(v_a_1701_);
lean_del_object(v___x_1697_);
return l_Lean_Meta_throwTypeExpected___redArg(v_expr_1695_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_);
}
}
}
else
{
lean_object* v_a_1727_; uint8_t v_tag_1728_; 
lean_del_object(v___x_1697_);
lean_dec_ref(v_expr_1695_);
v_a_1727_ = lean_ctor_get(v___x_1700_, 0);
lean_inc(v_a_1727_);
lean_dec_ref_known(v___x_1700_, 1);
v_tag_1728_ = 1;
struct lean_results_1 _res = {v_a_1727_, v_tag_1728_};
return _res;
}
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___y_1693_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 1, v___x_1729_);
v___x_1731_ = v___x_1697_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_expr_1695_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
uint8_t v_tag_1732_; 
v_tag_1732_ = 0;
struct lean_results_1 _res = {v___x_1731_, v_tag_1732_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1736_; 
lean_dec_ref(v_r_1683_);
v_tag_1736_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1736_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType___boxed(lean_object* v_r_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType(v_r_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
lean_dec(v_a_1743_);
lean_dec_ref(v_a_1742_);
lean_dec(v_a_1741_);
lean_dec_ref(v_a_1740_);
lean_dec(v_a_1739_);
lean_dec(v_a_1738_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(lean_object* v_msg_1746_){
_start:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1747_ = l_Lean_instInhabitedExpr;
v___x_1748_ = lean_panic_fn_borrowed(v___x_1747_, v_msg_1746_);
return v___x_1748_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1752_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__2));
v___x_1753_ = lean_unsigned_to_nat(18u);
v___x_1754_ = lean_unsigned_to_nat(1968u);
v___x_1755_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__1));
v___x_1756_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__0));
v___x_1757_ = l_mkPanicMessageWithDecl(v___x_1756_, v___x_1755_, v___x_1754_, v___x_1753_, v___x_1752_);
return v___x_1757_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp(lean_object* v_e_1758_, lean_object* v_f_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_){
_start:
{
lean_object* v___y_1769_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1782_; lean_object* v_fType_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; uint8_t v___x_1824_; 
v___x_1824_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_1761_);
if (v___x_1824_ == 0)
{
if (lean_ptr_tag(v_e_1758_) == 5)
{
lean_object* v_expr_1825_; lean_object* v_expr_1826_; lean_object* v_fn_1827_; lean_object* v_arg_1828_; size_t v___x_1829_; size_t v___x_1830_; uint8_t v___x_1831_; 
v_expr_1825_ = lean_ctor_get(v_f_1759_, 0);
lean_inc_ref(v_expr_1825_);
lean_dec_ref(v_f_1759_);
v_expr_1826_ = lean_ctor_get(v_a_1760_, 0);
lean_inc_ref(v_expr_1826_);
lean_dec_ref(v_a_1760_);
v_fn_1827_ = lean_ctor_get(v_e_1758_, 0);
v_arg_1828_ = lean_ctor_get(v_e_1758_, 1);
v___x_1829_ = lean_ptr_addr(v_fn_1827_);
v___x_1830_ = lean_ptr_addr(v_expr_1825_);
v___x_1831_ = lean_usize_dec_eq(v___x_1829_, v___x_1830_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; 
lean_dec_ref_known(v_e_1758_, 2);
v___x_1832_ = l_Lean_Expr_app___override(v_expr_1825_, v_expr_1826_);
v___y_1769_ = v___x_1832_;
goto v___jp_1768_;
}
else
{
size_t v___x_1833_; size_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1833_ = lean_ptr_addr(v_arg_1828_);
v___x_1834_ = lean_ptr_addr(v_expr_1826_);
v___x_1835_ = lean_usize_dec_eq(v___x_1833_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; 
lean_dec_ref_known(v_e_1758_, 2);
v___x_1836_ = l_Lean_Expr_app___override(v_expr_1825_, v_expr_1826_);
v___y_1769_ = v___x_1836_;
goto v___jp_1768_;
}
else
{
lean_dec_ref(v_expr_1826_);
lean_dec_ref(v_expr_1825_);
v___y_1769_ = v_e_1758_;
goto v___jp_1768_;
}
}
}
else
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v___x_1837_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3);
v___x_1838_ = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(v___x_1837_);
v___y_1769_ = v___x_1838_;
goto v___jp_1768_;
}
}
else
{
lean_object* v___y_1839_; uint8_t v___y_1840_; 
lean_inc_ref(v_f_1759_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_f_1759_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_);
v___y_1839_ = _res.v0;
v___y_1840_ = _res.v1;
}
if (v___y_1840_ == 0)
{
uint8_t v___x_1841_; 
v___x_1841_ = l_Lean_Expr_isForall(v___y_1839_);
if (v___x_1841_ == 0)
{
lean_object* v___x_1842_; 
v___x_1842_ = lean_whnf(v___y_1839_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_);
if (lean_ptr_tag(v___x_1842_) == 0)
{
lean_object* v_a_1843_; 
v_a_1843_ = lean_ctor_get(v___x_1842_, 0);
lean_inc(v_a_1843_);
lean_dec_ref_known(v___x_1842_, 1);
v_fType_1799_ = v_a_1843_;
v___y_1800_ = v_a_1762_;
v___y_1801_ = v_a_1763_;
v___y_1802_ = v_a_1764_;
v___y_1803_ = v_a_1765_;
v___y_1804_ = v_a_1766_;
goto v___jp_1798_;
}
else
{
lean_object* v_a_1844_; uint8_t v_tag_1845_; 
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v_a_1844_ = lean_ctor_get(v___x_1842_, 0);
lean_inc(v_a_1844_);
lean_dec_ref_known(v___x_1842_, 1);
v_tag_1845_ = 1;
struct lean_results_1 _res = {v_a_1844_, v_tag_1845_};
return _res;
}
}
else
{
v_fType_1799_ = v___y_1839_;
v___y_1800_ = v_a_1762_;
v___y_1801_ = v_a_1763_;
v___y_1802_ = v_a_1764_;
v___y_1803_ = v_a_1765_;
v___y_1804_ = v_a_1766_;
goto v___jp_1798_;
}
}
else
{
uint8_t v_tag_1846_; 
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v_tag_1846_ = 1;
struct lean_results_1 _res = {v___y_1839_, v_tag_1846_};
return _res;
}
}
v___jp_1768_:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; uint8_t v_tag_1772_; 
v___x_1770_ = lean_box(0);
v___x_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___y_1769_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
v_tag_1772_ = 0;
struct lean_results_1 _res = {v___x_1771_, v_tag_1772_};
return _res;
}
v___jp_1773_:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; uint8_t v_tag_1780_; 
v___x_1777_ = lean_expr_instantiate1(v___y_1775_, v___y_1774_);
lean_dec_ref(v___y_1774_);
lean_dec_ref(v___y_1775_);
v___x_1778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
v___x_1779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1779_, 0, v___y_1776_);
lean_ctor_set(v___x_1779_, 1, v___x_1778_);
v_tag_1780_ = 0;
struct lean_results_1 _res = {v___x_1779_, v_tag_1780_};
return _res;
}
v___jp_1781_:
{
if (lean_ptr_tag(v_e_1758_) == 5)
{
lean_object* v_expr_1783_; lean_object* v_expr_1784_; lean_object* v_fn_1785_; lean_object* v_arg_1786_; size_t v___x_1787_; size_t v___x_1788_; uint8_t v___x_1789_; 
v_expr_1783_ = lean_ctor_get(v_f_1759_, 0);
lean_inc_ref(v_expr_1783_);
lean_dec_ref(v_f_1759_);
v_expr_1784_ = lean_ctor_get(v_a_1760_, 0);
lean_inc_ref(v_expr_1784_);
lean_dec_ref(v_a_1760_);
v_fn_1785_ = lean_ctor_get(v_e_1758_, 0);
v_arg_1786_ = lean_ctor_get(v_e_1758_, 1);
v___x_1787_ = lean_ptr_addr(v_fn_1785_);
v___x_1788_ = lean_ptr_addr(v_expr_1783_);
v___x_1789_ = lean_usize_dec_eq(v___x_1787_, v___x_1788_);
if (v___x_1789_ == 0)
{
lean_object* v___x_1790_; 
lean_dec_ref_known(v_e_1758_, 2);
lean_inc_ref(v_expr_1784_);
v___x_1790_ = l_Lean_Expr_app___override(v_expr_1783_, v_expr_1784_);
v___y_1774_ = v_expr_1784_;
v___y_1775_ = v___y_1782_;
v___y_1776_ = v___x_1790_;
goto v___jp_1773_;
}
else
{
size_t v___x_1791_; size_t v___x_1792_; uint8_t v___x_1793_; 
v___x_1791_ = lean_ptr_addr(v_arg_1786_);
v___x_1792_ = lean_ptr_addr(v_expr_1784_);
v___x_1793_ = lean_usize_dec_eq(v___x_1791_, v___x_1792_);
if (v___x_1793_ == 0)
{
lean_object* v___x_1794_; 
lean_dec_ref_known(v_e_1758_, 2);
lean_inc_ref(v_expr_1784_);
v___x_1794_ = l_Lean_Expr_app___override(v_expr_1783_, v_expr_1784_);
v___y_1774_ = v_expr_1784_;
v___y_1775_ = v___y_1782_;
v___y_1776_ = v___x_1794_;
goto v___jp_1773_;
}
else
{
lean_dec_ref(v_expr_1783_);
v___y_1774_ = v_expr_1784_;
v___y_1775_ = v___y_1782_;
v___y_1776_ = v_e_1758_;
goto v___jp_1773_;
}
}
}
else
{
lean_object* v_expr_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v_expr_1795_ = lean_ctor_get(v_a_1760_, 0);
lean_inc_ref(v_expr_1795_);
lean_dec_ref(v_a_1760_);
v___x_1796_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__3);
v___x_1797_ = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(v___x_1796_);
v___y_1774_ = v_expr_1795_;
v___y_1775_ = v___y_1782_;
v___y_1776_ = v___x_1797_;
goto v___jp_1773_;
}
}
v___jp_1798_:
{
if (lean_ptr_tag(v_fType_1799_) == 7)
{
lean_object* v_binderType_1805_; lean_object* v_body_1806_; lean_object* v___y_1807_; uint8_t v___y_1808_; 
v_binderType_1805_ = lean_ctor_get(v_fType_1799_, 1);
lean_inc_ref(v_binderType_1805_);
v_body_1806_ = lean_ctor_get(v_fType_1799_, 2);
lean_inc_ref(v_body_1806_);
lean_dec_ref_known(v_fType_1799_, 3);
lean_inc_ref(v_a_1760_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_a_1760_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1807_ = _res.v0;
v___y_1808_ = _res.v1;
}
if (v___y_1808_ == 0)
{
lean_object* v___y_1809_; uint8_t v___y_1810_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_1805_, v___y_1807_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
uint8_t v___x_1811_; 
v___x_1811_ = lean_unbox(v___y_1809_);
lean_dec(v___y_1809_);
if (v___x_1811_ == 0)
{
lean_object* v_expr_1812_; lean_object* v_expr_1813_; lean_object* v___y_1814_; uint8_t v___y_1815_; 
v_expr_1812_ = lean_ctor_get(v_f_1759_, 0);
v_expr_1813_ = lean_ctor_get(v_a_1760_, 0);
lean_inc_ref(v_expr_1813_);
lean_inc_ref(v_expr_1812_);
{
struct lean_results_1 _res = l_Lean_Meta_throwAppTypeMismatch___redArg(v_expr_1812_, v_expr_1813_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
if (v___y_1815_ == 0)
{
lean_dec(v___y_1814_);
v___y_1782_ = v_body_1806_;
goto v___jp_1781_;
}
else
{
uint8_t v_tag_1816_; 
lean_dec_ref(v_body_1806_);
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v_tag_1816_ = 1;
struct lean_results_1 _res = {v___y_1814_, v_tag_1816_};
return _res;
}
}
else
{
v___y_1782_ = v_body_1806_;
goto v___jp_1781_;
}
}
else
{
uint8_t v_tag_1817_; 
lean_dec_ref(v_body_1806_);
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v_tag_1817_ = 1;
struct lean_results_1 _res = {v___y_1809_, v_tag_1817_};
return _res;
}
}
else
{
uint8_t v_tag_1818_; 
lean_dec_ref(v_body_1806_);
lean_dec_ref(v_binderType_1805_);
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_f_1759_);
lean_dec_ref(v_e_1758_);
v_tag_1818_ = 1;
struct lean_results_1 _res = {v___y_1807_, v_tag_1818_};
return _res;
}
}
else
{
lean_object* v_expr_1819_; lean_object* v_expr_1820_; lean_object* v___x_1821_; 
lean_dec_ref(v_fType_1799_);
lean_dec_ref(v_e_1758_);
v_expr_1819_ = lean_ctor_get(v_f_1759_, 0);
lean_inc_ref(v_expr_1819_);
lean_dec_ref(v_f_1759_);
v_expr_1820_ = lean_ctor_get(v_a_1760_, 0);
lean_inc_ref(v_expr_1820_);
lean_dec_ref(v_a_1760_);
v___x_1821_ = l_Lean_Expr_app___override(v_expr_1819_, v_expr_1820_);
return l_Lean_Meta_throwFunctionExpected___redArg(v___x_1821_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___boxed(lean_object* v_e_1847_, lean_object* v_f_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_){
_start:
{
lean_object* v_res_1857_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp(v_e_1847_, v_f_1848_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_);
v_res_1857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1857_, 0, _res.v0);
}
lean_dec(v_a_1855_);
lean_dec_ref(v_a_1854_);
lean_dec(v_a_1853_);
lean_dec_ref(v_a_1852_);
lean_dec(v_a_1851_);
lean_dec(v_a_1850_);
return v_res_1857_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; 
v___x_1859_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__2));
v___x_1860_ = lean_unsigned_to_nat(37u);
v___x_1861_ = lean_unsigned_to_nat(345u);
v___x_1862_ = ((lean_object*)(l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__0));
v___x_1863_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst___lam__0___closed__0));
v___x_1864_ = l_mkPanicMessageWithDecl(v___x_1863_, v___x_1862_, v___x_1861_, v___x_1860_, v___x_1859_);
return v___x_1864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg(lean_object* v_fvars_1865_, lean_object* v_i_1866_, lean_object* v_a_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_zero_1875_; uint8_t v_isZero_1876_; 
v_zero_1875_ = lean_unsigned_to_nat(0u);
v_isZero_1876_ = lean_nat_dec_eq(v_i_1866_, v_zero_1875_);
if (v_isZero_1876_ == 1)
{
uint8_t v_tag_1877_; 
lean_dec(v_i_1866_);
v_tag_1877_ = 0;
struct lean_results_1 _res = {v_a_1867_, v_tag_1877_};
return _res;
}
else
{
lean_object* v_one_1878_; lean_object* v_n_1879_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1891_; lean_object* v___x_1895_; 
v_one_1878_ = lean_unsigned_to_nat(1u);
v_n_1879_ = lean_nat_sub(v_i_1866_, v_one_1878_);
lean_dec(v_i_1866_);
v___x_1895_ = lean_array_fget_borrowed(v_fvars_1865_, v_n_1879_);
if (lean_obj_tag(v___x_1895_) == 1)
{
lean_object* v_fvarId_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; 
v_fvarId_1896_ = lean_ctor_get(v___x_1895_, 0);
{
struct lean_results_1 _res = l_Lean_FVarId_findDecl_x3f___redArg(v_fvarId_1896_, v___y_1870_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
if (v___y_1898_ == 0)
{
if (lean_obj_tag(v___y_1897_) == 1)
{
lean_object* v_val_1899_; 
v_val_1899_ = lean_ctor_get(v___y_1897_, 0);
lean_inc(v_val_1899_);
lean_dec_ref_known(v___y_1897_, 1);
if (lean_obj_tag(v_val_1899_) == 0)
{
lean_object* v_userName_1900_; lean_object* v_type_1901_; uint8_t v_bi_1902_; lean_object* v_expr_1903_; lean_object* v_type_x3f_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1926_; 
v_userName_1900_ = lean_ctor_get(v_val_1899_, 2);
lean_inc(v_userName_1900_);
v_type_1901_ = lean_ctor_get(v_val_1899_, 3);
lean_inc_ref(v_type_1901_);
v_bi_1902_ = lean_ctor_get_uint8(v_val_1899_, sizeof(void*)*4);
lean_dec_ref_known(v_val_1899_, 4);
v_expr_1903_ = lean_ctor_get(v_a_1867_, 0);
v_type_x3f_1904_ = lean_ctor_get(v_a_1867_, 1);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_a_1867_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1906_ = v_a_1867_;
v_isShared_1907_ = v_isSharedCheck_1926_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_type_x3f_1904_);
lean_inc(v_expr_1903_);
lean_dec(v_a_1867_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1926_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___y_1911_; 
v___x_1908_ = lean_expr_abstract_range(v_type_1901_, v_n_1879_, v_fvars_1865_);
lean_dec_ref(v_type_1901_);
lean_inc_ref(v___x_1908_);
lean_inc(v_userName_1900_);
v___x_1909_ = l_Lean_Expr_lam___override(v_userName_1900_, v___x_1908_, v_expr_1903_, v_bi_1902_);
if (!lean_is_scalar(v_type_x3f_1904_))
{
lean_object* v_val_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1925_; 
v_val_1917_ = lean_ctor_get(v_type_x3f_1904_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_type_x3f_1904_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1919_ = v_type_x3f_1904_;
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_val_1917_);
lean_dec(v_type_x3f_1904_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1921_ = l_Lean_Expr_forallE___override(v_userName_1900_, v___x_1908_, v_val_1917_, v_bi_1902_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 0, v___x_1921_);
v___x_1923_ = v___x_1919_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
v___y_1911_ = v___x_1923_;
goto v___jp_1910_;
}
}
}
else
{
lean_dec_ref(v___x_1908_);
lean_dec(v_userName_1900_);
v___y_1911_ = v_type_x3f_1904_;
goto v___jp_1910_;
}
v___jp_1910_:
{
lean_object* v___x_1913_; 
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 1, v___y_1911_);
lean_ctor_set(v___x_1906_, 0, v___x_1909_);
v___x_1913_ = v___x_1906_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v___x_1909_);
lean_ctor_set(v_reuseFailAlloc_1916_, 1, v___y_1911_);
v___x_1913_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
v_i_1866_ = v_n_1879_;
v_a_1867_ = v___x_1913_;
goto _start;
}
}
}
}
else
{
lean_object* v_userName_1927_; lean_object* v_type_1928_; lean_object* v_value_1929_; uint8_t v_nondep_1930_; uint8_t v_nondep_1932_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
v_userName_1927_ = lean_ctor_get(v_val_1899_, 2);
lean_inc(v_userName_1927_);
v_type_1928_ = lean_ctor_get(v_val_1899_, 3);
lean_inc_ref(v_type_1928_);
v_value_1929_ = lean_ctor_get(v_val_1899_, 4);
lean_inc_ref(v_value_1929_);
v_nondep_1930_ = lean_ctor_get_uint8(v_val_1899_, sizeof(void*)*5);
lean_dec_ref_known(v_val_1899_, 5);
{
struct lean_results_1 _res = l_Lean_Meta_getZetaDeltaFVarIds___redArg(v___y_1871_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
if (v___y_1943_ == 0)
{
uint8_t v___x_1944_; 
v___x_1944_ = 1;
if (v_nondep_1930_ == 0)
{
uint8_t v___x_1945_; 
v___x_1945_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitDepExpr_spec__0___redArg(v_fvarId_1896_, v___y_1942_);
lean_dec(v___y_1942_);
if (v___x_1945_ == 0)
{
lean_object* v___y_1946_; uint8_t v___y_1947_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_incCount___redArg(v___y_1869_);
v___y_1946_ = _res.v0;
v___y_1947_ = _res.v1;
}
lean_dec(v___y_1946_);
v_nondep_1932_ = v___x_1944_;
goto v___jp_1931_;
}
else
{
v_nondep_1932_ = v_nondep_1930_;
goto v___jp_1931_;
}
}
else
{
lean_dec(v___y_1942_);
v_nondep_1932_ = v___x_1944_;
goto v___jp_1931_;
}
}
else
{
uint8_t v_tag_1948_; 
lean_dec_ref(v_value_1929_);
lean_dec_ref(v_type_1928_);
lean_dec(v_userName_1927_);
lean_dec(v_n_1879_);
lean_dec_ref(v_a_1867_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1942_, v_tag_1948_};
return _res;
}
v___jp_1931_:
{
lean_object* v_expr_1933_; lean_object* v_type_x3f_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
v_expr_1933_ = lean_ctor_get(v_a_1867_, 0);
lean_inc_ref(v_expr_1933_);
v_type_x3f_1934_ = lean_ctor_get(v_a_1867_, 1);
lean_inc(v_type_x3f_1934_);
lean_dec_ref(v_a_1867_);
v___x_1935_ = lean_expr_abstract_range(v_type_1928_, v_n_1879_, v_fvars_1865_);
lean_dec_ref(v_type_1928_);
v___x_1936_ = lean_expr_abstract_range(v_value_1929_, v_n_1879_, v_fvars_1865_);
lean_dec_ref(v_value_1929_);
lean_inc_ref(v___x_1936_);
lean_inc_ref(v___x_1935_);
lean_inc(v_userName_1927_);
v___x_1937_ = l_Lean_Expr_letE___override(v_userName_1927_, v___x_1935_, v___x_1936_, v_expr_1933_, v_nondep_1932_);
if (!lean_is_scalar(v_type_x3f_1934_))
{
lean_object* v_val_1938_; uint8_t v___x_1939_; 
v_val_1938_ = lean_ctor_get(v_type_x3f_1934_, 0);
lean_inc(v_val_1938_);
lean_dec_ref_known(v_type_x3f_1934_, 1);
v___x_1939_ = lean_expr_has_loose_bvar(v_val_1938_, v_zero_1875_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; 
lean_dec_ref(v___x_1936_);
lean_dec_ref(v___x_1935_);
lean_dec(v_userName_1927_);
v___x_1940_ = lean_expr_lower_loose_bvars(v_val_1938_, v_one_1878_, v_one_1878_);
lean_dec(v_val_1938_);
v___y_1887_ = v___x_1937_;
v___y_1888_ = v___x_1940_;
goto v___jp_1886_;
}
else
{
lean_object* v___x_1941_; 
v___x_1941_ = l_Lean_Expr_letE___override(v_userName_1927_, v___x_1935_, v___x_1936_, v_val_1938_, v_nondep_1932_);
v___y_1887_ = v___x_1937_;
v___y_1888_ = v___x_1941_;
goto v___jp_1886_;
}
}
else
{
lean_dec_ref(v___x_1936_);
lean_dec_ref(v___x_1935_);
lean_dec(v_userName_1927_);
v___y_1881_ = v___x_1937_;
v___y_1882_ = v_type_x3f_1934_;
goto v___jp_1880_;
}
}
}
}
else
{
lean_object* v___x_1949_; 
lean_dec(v___y_1897_);
lean_dec_ref(v_a_1867_);
lean_inc(v_fvarId_1896_);
{
struct lean_results_1 _res = l_Lean_FVarId_throwUnknown___redArg(v_fvarId_1896_, v___y_1872_, v___y_1873_);
v___x_1949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1949_, 0, _res.v0);
}
v___y_1891_ = v___x_1949_;
goto v___jp_1890_;
}
}
else
{
uint8_t v_tag_1950_; 
lean_dec(v_n_1879_);
lean_dec_ref(v_a_1867_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1897_, v_tag_1950_};
return _res;
}
}
else
{
lean_object* v___x_1951_; lean_object* v___x_1952_; 
lean_dec_ref(v_a_1867_);
v___x_1951_ = lean_obj_once(&l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__1, &l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__1_once, _init_l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__1(v___x_1951_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
v___x_1952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1952_, 0, _res.v0);
}
v___y_1891_ = v___x_1952_;
goto v___jp_1890_;
}
v___jp_1880_:
{
lean_object* v___x_1883_; 
v___x_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___y_1881_);
lean_ctor_set(v___x_1883_, 1, v___y_1882_);
v_i_1866_ = v_n_1879_;
v_a_1867_ = v___x_1883_;
goto _start;
}
v___jp_1886_:
{
lean_object* v___x_1889_; 
v___x_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1889_, 0, v___y_1888_);
v___y_1881_ = v___y_1887_;
v___y_1882_ = v___x_1889_;
goto v___jp_1880_;
}
v___jp_1890_:
{
if (lean_ptr_tag(v___y_1891_) == 0)
{
lean_object* v_a_1892_; 
v_a_1892_ = lean_ctor_get(v___y_1891_, 0);
lean_inc(v_a_1892_);
lean_dec_ref_known(v___y_1891_, 1);
v_i_1866_ = v_n_1879_;
v_a_1867_ = v_a_1892_;
goto _start;
}
else
{
lean_dec(v_n_1879_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1891_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1891_);
lean_dec_ref(v___y_1891_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg___boxed(lean_object* v_fvars_1953_, lean_object* v_i_1954_, lean_object* v_a_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_){
_start:
{
lean_object* v_res_1963_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg(v_fvars_1953_, v_i_1954_, v_a_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
lean_dec(v___y_1959_);
lean_dec_ref(v___y_1958_);
lean_dec(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v_fvars_1953_);
return v_res_1963_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__1(lean_object* v_a_1964_, lean_object* v_a_1965_){
_start:
{
if (!lean_is_scalar(v_a_1964_))
{
lean_object* v_head_1967_; lean_object* v_tail_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1977_; 
v_head_1967_ = lean_ctor_get(v_a_1964_, 0);
v_tail_1968_ = lean_ctor_get(v_a_1964_, 1);
v_isSharedCheck_1977_ = !lean_is_exclusive(v_a_1964_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1970_ = v_a_1964_;
v_isShared_1971_ = v_isSharedCheck_1977_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_tail_1968_);
lean_inc(v_head_1967_);
lean_dec(v_a_1964_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1977_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1972_; lean_object* v___x_1974_; 
v___x_1972_ = l_Lean_MessageData_ofExpr(v_head_1967_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 1, v_a_1965_);
lean_ctor_set(v___x_1970_, 0, v___x_1972_);
v___x_1974_ = v___x_1970_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v___x_1972_);
lean_ctor_set(v_reuseFailAlloc_1976_, 1, v_a_1965_);
v___x_1974_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
v_a_1964_ = v_tail_1968_;
v_a_1965_ = v___x_1974_;
goto _start;
}
}
}
else
{
lean_object* v___x_1966_; 
v___x_1966_ = l_List_reverse___redArg(v_a_1965_);
return v___x_1966_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg(lean_object* v_cls_1981_, lean_object* v_msg_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v_ref_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; lean_object* v___x_1991_; lean_object* v_traceState_1992_; lean_object* v_env_1993_; lean_object* v_nextMacroScope_1994_; lean_object* v_ngen_1995_; lean_object* v_auxDeclNGen_1996_; lean_object* v_cache_1997_; lean_object* v_recordedDeps_1998_; lean_object* v_messages_1999_; lean_object* v_infoState_2000_; lean_object* v_snapshotTasks_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2029_; 
v_ref_1988_ = lean_ctor_get(v___y_1985_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v___y_1989_ = _res.v0;
v___y_1990_ = _res.v1;
}
v___x_1991_ = lean_st_ref_take(v___y_1986_);
v_traceState_1992_ = lean_ctor_get(v___x_1991_, 4);
v_env_1993_ = lean_ctor_get(v___x_1991_, 0);
v_nextMacroScope_1994_ = lean_ctor_get(v___x_1991_, 1);
v_ngen_1995_ = lean_ctor_get(v___x_1991_, 2);
v_auxDeclNGen_1996_ = lean_ctor_get(v___x_1991_, 3);
v_cache_1997_ = lean_ctor_get(v___x_1991_, 5);
v_recordedDeps_1998_ = lean_ctor_get(v___x_1991_, 6);
v_messages_1999_ = lean_ctor_get(v___x_1991_, 7);
v_infoState_2000_ = lean_ctor_get(v___x_1991_, 8);
v_snapshotTasks_2001_ = lean_ctor_get(v___x_1991_, 9);
v_isSharedCheck_2029_ = !lean_is_exclusive(v___x_1991_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2003_ = v___x_1991_;
v_isShared_2004_ = v_isSharedCheck_2029_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_snapshotTasks_2001_);
lean_inc(v_infoState_2000_);
lean_inc(v_messages_1999_);
lean_inc(v_recordedDeps_1998_);
lean_inc(v_cache_1997_);
lean_inc(v_traceState_1992_);
lean_inc(v_auxDeclNGen_1996_);
lean_inc(v_ngen_1995_);
lean_inc(v_nextMacroScope_1994_);
lean_inc(v_env_1993_);
lean_dec(v___x_1991_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2029_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
uint64_t v_tid_2005_; lean_object* v_traces_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2028_; 
v_tid_2005_ = lean_ctor_get_uint64(v_traceState_1992_, sizeof(void*)*1);
v_traces_2006_ = lean_ctor_get(v_traceState_1992_, 0);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_traceState_1992_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_2008_ = v_traceState_1992_;
v_isShared_2009_ = v_isSharedCheck_2028_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_traces_2006_);
lean_dec(v_traceState_1992_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2028_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; double v___x_2012_; uint8_t v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2021_; 
v___x_2010_ = lean_box(0);
v___x_2011_ = lean_box(0);
v___x_2012_ = lean_float_of_bits(0ULL);
v___x_2013_ = 0;
v___x_2014_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0));
v___x_2015_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2015_, 0, v_cls_1981_);
lean_ctor_set(v___x_2015_, 1, v___x_2011_);
lean_ctor_set(v___x_2015_, 2, v___x_2014_);
lean_ctor_set_float(v___x_2015_, sizeof(void*)*3, v___x_2012_);
lean_ctor_set_float(v___x_2015_, sizeof(void*)*3 + 8, v___x_2012_);
lean_ctor_set_uint8(v___x_2015_, sizeof(void*)*3 + 16, v___x_2013_);
v___x_2016_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__1));
v___x_2017_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2015_);
lean_ctor_set(v___x_2017_, 1, v___y_1989_);
lean_ctor_set(v___x_2017_, 2, v___x_2016_);
lean_inc(v_ref_1988_);
v___x_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2018_, 0, v_ref_1988_);
lean_ctor_set(v___x_2018_, 1, v___x_2017_);
v___x_2019_ = l_Lean_PersistentArray_push___redArg(v_traces_2006_, v___x_2018_);
if (v_isShared_2009_ == 0)
{
lean_ctor_set(v___x_2008_, 0, v___x_2019_);
v___x_2021_ = v___x_2008_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v___x_2019_);
lean_ctor_set_uint64(v_reuseFailAlloc_2027_, sizeof(void*)*1, v_tid_2005_);
v___x_2021_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
lean_object* v___x_2023_; 
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 4, v___x_2021_);
v___x_2023_ = v___x_2003_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_env_1993_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_nextMacroScope_1994_);
lean_ctor_set(v_reuseFailAlloc_2026_, 2, v_ngen_1995_);
lean_ctor_set(v_reuseFailAlloc_2026_, 3, v_auxDeclNGen_1996_);
lean_ctor_set(v_reuseFailAlloc_2026_, 4, v___x_2021_);
lean_ctor_set(v_reuseFailAlloc_2026_, 5, v_cache_1997_);
lean_ctor_set(v_reuseFailAlloc_2026_, 6, v_recordedDeps_1998_);
lean_ctor_set(v_reuseFailAlloc_2026_, 7, v_messages_1999_);
lean_ctor_set(v_reuseFailAlloc_2026_, 8, v_infoState_2000_);
lean_ctor_set(v_reuseFailAlloc_2026_, 9, v_snapshotTasks_2001_);
v___x_2023_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
lean_object* v___x_2024_; uint8_t v_tag_2025_; 
v___x_2024_ = lean_st_ref_put(v___y_1986_, v___x_2023_);
v_tag_2025_ = 0;
struct lean_results_1 _res = {v___x_2010_, v_tag_2025_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___boxed(lean_object* v_cls_2030_, lean_object* v_msg_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg(v_cls_2030_, v_msg_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
return v_res_2037_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6(void){
_start:
{
lean_object* v_cls_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v_cls_2048_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3));
v___x_2049_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5));
v___x_2050_ = l_Lean_Name_append(v___x_2049_, v_cls_2048_);
return v___x_2050_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__8(void){
_start:
{
lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2052_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__7));
v___x_2053_ = l_Lean_stringToMessageData(v___x_2052_);
return v___x_2053_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__10(void){
_start:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2055_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__9));
v___x_2056_ = l_Lean_stringToMessageData(v___x_2055_);
return v___x_2056_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__12(void){
_start:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2058_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__11));
v___x_2059_ = l_Lean_stringToMessageData(v___x_2058_);
return v___x_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize(lean_object* v_fvars_2065_, lean_object* v_body_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_){
_start:
{
lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v_toCold_2106_; lean_object* v_options_2107_; uint8_t v_hasTrace_2108_; 
v_toCold_2106_ = lean_ctor_get(v_a_2071_, 0);
v_options_2107_ = lean_ctor_get(v_toCold_2106_, 2);
v_hasTrace_2108_ = lean_ctor_get_uint8(v_options_2107_, sizeof(void*)*1);
if (v_hasTrace_2108_ == 0)
{
v___y_2088_ = v_a_2067_;
v___y_2089_ = v_a_2068_;
v___y_2090_ = v_a_2069_;
v___y_2091_ = v_a_2070_;
v___y_2092_ = v_a_2071_;
v___y_2093_ = v_a_2072_;
goto v___jp_2087_;
}
else
{
lean_object* v_inheritedTraceOptions_2109_; lean_object* v_cls_2110_; lean_object* v___x_2111_; uint8_t v___x_2112_; 
v_inheritedTraceOptions_2109_ = lean_ctor_get(v_toCold_2106_, 11);
v_cls_2110_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3));
v___x_2111_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6);
v___x_2112_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2109_, v_options_2107_, v___x_2111_);
if (v___x_2112_ == 0)
{
v___y_2088_ = v_a_2067_;
v___y_2089_ = v_a_2068_;
v___y_2090_ = v_a_2069_;
v___y_2091_ = v_a_2070_;
v___y_2092_ = v_a_2071_;
v___y_2093_ = v_a_2072_;
goto v___jp_2087_;
}
else
{
lean_object* v_expr_2113_; lean_object* v_type_x3f_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___y_2127_; 
v_expr_2113_ = lean_ctor_get(v_body_2066_, 0);
v_type_x3f_2114_ = lean_ctor_get(v_body_2066_, 1);
v___x_2115_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__8, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__8_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__8);
lean_inc_ref(v_fvars_2065_);
v___x_2116_ = lean_array_to_list(v_fvars_2065_);
v___x_2117_ = lean_box(0);
v___x_2118_ = l_List_mapTR_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__1(v___x_2116_, v___x_2117_);
v___x_2119_ = l_Lean_MessageData_ofList(v___x_2118_);
v___x_2120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2115_);
lean_ctor_set(v___x_2120_, 1, v___x_2119_);
v___x_2121_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__10, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__10_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__10);
v___x_2122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2120_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
lean_inc_ref(v_expr_2113_);
v___x_2123_ = l_Lean_MessageData_ofExpr(v_expr_2113_);
v___x_2124_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__12, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__12_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__12);
v___x_2125_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2123_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
if (!lean_is_scalar(v_type_x3f_2114_))
{
lean_object* v_val_2135_; lean_object* v___x_2136_; 
v_val_2135_ = lean_ctor_get(v_type_x3f_2114_, 0);
lean_inc(v_val_2135_);
v___x_2136_ = l_Lean_MessageData_ofExpr(v_val_2135_);
v___y_2127_ = v___x_2136_;
goto v___jp_2126_;
}
else
{
lean_object* v___x_2134_; 
v___x_2134_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__15));
v___y_2127_ = v___x_2134_;
goto v___jp_2126_;
}
v___jp_2126_:
{
lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___y_2131_; uint8_t v___y_2132_; 
v___x_2128_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2125_);
lean_ctor_set(v___x_2128_, 1, v___y_2127_);
v___x_2129_ = l_Lean_indentD(v___x_2128_);
v___x_2130_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2122_);
lean_ctor_set(v___x_2130_, 1, v___x_2129_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg(v_cls_2110_, v___x_2130_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
v___y_2131_ = _res.v0;
v___y_2132_ = _res.v1;
}
if (v___y_2132_ == 0)
{
lean_dec(v___y_2131_);
v___y_2088_ = v_a_2067_;
v___y_2089_ = v_a_2068_;
v___y_2090_ = v_a_2069_;
v___y_2091_ = v_a_2070_;
v___y_2092_ = v_a_2071_;
v___y_2093_ = v_a_2072_;
goto v___jp_2087_;
}
else
{
uint8_t v_tag_2133_; 
lean_dec_ref(v_body_2066_);
lean_dec_ref(v_fvars_2065_);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v___y_2131_, v_tag_2133_};
return _res;
}
}
}
}
v___jp_2074_:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___y_2085_; uint8_t v___y_2086_; 
v___x_2083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___y_2078_);
lean_ctor_set(v___x_2083_, 1, v___y_2082_);
v___x_2084_ = lean_array_get_size(v_fvars_2065_);
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg(v_fvars_2065_, v___x_2084_, v___x_2083_, v___y_2077_, v___y_2080_, v___y_2076_, v___y_2075_, v___y_2081_, v___y_2079_);
v___y_2085_ = _res.v0;
v___y_2086_ = _res.v1;
}
lean_dec_ref(v_fvars_2065_);
struct lean_results_1 _res = {v___y_2085_, v___y_2086_};
return _res;
}
v___jp_2087_:
{
lean_object* v_expr_2094_; lean_object* v_type_x3f_2095_; lean_object* v___x_2096_; 
v_expr_2094_ = lean_ctor_get(v_body_2066_, 0);
lean_inc_ref(v_expr_2094_);
v_type_x3f_2095_ = lean_ctor_get(v_body_2066_, 1);
lean_inc(v_type_x3f_2095_);
lean_dec_ref(v_body_2066_);
v___x_2096_ = lean_expr_abstract(v_expr_2094_, v_fvars_2065_);
lean_dec_ref(v_expr_2094_);
if (!lean_is_scalar(v_type_x3f_2095_))
{
lean_object* v_val_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2105_; 
v_val_2097_ = lean_ctor_get(v_type_x3f_2095_, 0);
v_isSharedCheck_2105_ = !lean_is_exclusive(v_type_x3f_2095_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2099_ = v_type_x3f_2095_;
v_isShared_2100_ = v_isSharedCheck_2105_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_val_2097_);
lean_dec(v_type_x3f_2095_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2105_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2101_; lean_object* v___x_2103_; 
v___x_2101_ = lean_expr_abstract(v_val_2097_, v_fvars_2065_);
lean_dec(v_val_2097_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 0, v___x_2101_);
v___x_2103_ = v___x_2099_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2101_);
v___x_2103_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
v___y_2075_ = v___y_2091_;
v___y_2076_ = v___y_2090_;
v___y_2077_ = v___y_2088_;
v___y_2078_ = v___x_2096_;
v___y_2079_ = v___y_2093_;
v___y_2080_ = v___y_2089_;
v___y_2081_ = v___y_2092_;
v___y_2082_ = v___x_2103_;
goto v___jp_2074_;
}
}
}
else
{
v___y_2075_ = v___y_2091_;
v___y_2076_ = v___y_2090_;
v___y_2077_ = v___y_2088_;
v___y_2078_ = v___x_2096_;
v___y_2079_ = v___y_2093_;
v___y_2080_ = v___y_2089_;
v___y_2081_ = v___y_2092_;
v___y_2082_ = v_type_x3f_2095_;
goto v___jp_2074_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___boxed(lean_object* v_fvars_2137_, lean_object* v_body_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v_res_2146_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize(v_fvars_2137_, v_body_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_);
v_res_2146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2146_, 0, _res.v0);
}
lean_dec(v_a_2144_);
lean_dec_ref(v_a_2143_);
lean_dec(v_a_2142_);
lean_dec_ref(v_a_2141_);
lean_dec(v_a_2140_);
lean_dec(v_a_2139_);
return v_res_2146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0(lean_object* v_fvars_2147_, lean_object* v_n_2148_, lean_object* v_i_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___redArg(v_fvars_2147_, v_i_2149_, v_a_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0___boxed(lean_object* v_fvars_2161_, lean_object* v_n_2162_, lean_object* v_i_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_){
_start:
{
lean_object* v_res_2173_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__0(v_fvars_2161_, v_n_2162_, v_i_2163_, v_a_2164_, v_a_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_);
v_res_2173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2173_, 0, _res.v0);
}
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec(v_n_2162_);
lean_dec_ref(v_fvars_2161_);
return v_res_2173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2(lean_object* v_cls_2174_, lean_object* v_msg_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg(v_cls_2174_, v_msg_2175_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___boxed(lean_object* v_cls_2185_, lean_object* v_msg_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v_res_2194_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2(v_cls_2185_, v_msg_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
v_res_2194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2194_, 0, _res.v0);
}
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec(v___y_2187_);
return v_res_2194_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; 
v___x_2196_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__0));
v___x_2197_ = l_Lean_stringToMessageData(v___x_2196_);
return v___x_2197_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2199_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__2));
v___x_2200_ = l_Lean_stringToMessageData(v___x_2199_);
return v___x_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(lean_object* v_struct_2201_, lean_object* v_structName_2202_, lean_object* v_idx_2203_, lean_object* v_a_2204_, lean_object* v_00_u03b1_2205_, lean_object* v_x_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v_expr_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2230_; 
v_expr_2214_ = lean_ctor_get(v_struct_2201_, 0);
v_isSharedCheck_2230_ = !lean_is_exclusive(v_struct_2201_);
if (v_isSharedCheck_2230_ == 0)
{
lean_object* v_unused_2231_; 
v_unused_2231_ = lean_ctor_get(v_struct_2201_, 1);
lean_dec(v_unused_2231_);
v___x_2216_ = v_struct_2201_;
v_isShared_2217_ = v_isSharedCheck_2230_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_expr_2214_);
lean_dec(v_struct_2201_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2230_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2222_; 
v___x_2218_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1);
v___x_2219_ = l_Lean_mkProj(v_structName_2202_, v_idx_2203_, v_expr_2214_);
v___x_2220_ = l_Lean_indentExpr(v___x_2219_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set_tag(v___x_2216_, 8);
lean_ctor_set(v___x_2216_, 1, v___x_2220_);
lean_ctor_set(v___x_2216_, 0, v___x_2218_);
v___x_2222_ = v___x_2216_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v___x_2218_);
lean_ctor_set(v_reuseFailAlloc_2229_, 1, v___x_2220_);
v___x_2222_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2223_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3);
v___x_2224_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2224_, 0, v___x_2222_);
lean_ctor_set(v___x_2224_, 1, v___x_2223_);
v___x_2225_ = l_Lean_indentExpr(v_a_2204_);
v___x_2226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2224_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v___x_2226_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___boxed(lean_object* v_struct_2232_, lean_object* v_structName_2233_, lean_object* v_idx_2234_, lean_object* v_a_2235_, lean_object* v_00_u03b1_2236_, lean_object* v_x_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v_res_2245_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2232_, v_structName_2233_, v_idx_2234_, v_a_2235_, v_00_u03b1_2236_, v_x_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
v_res_2245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2245_, 0, _res.v0);
}
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
lean_dec(v___y_2241_);
lean_dec_ref(v___y_2240_);
lean_dec(v___y_2239_);
lean_dec(v___y_2238_);
return v_res_2245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__0(lean_object* v_constName_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v___x_2254_; lean_object* v_env_2255_; uint8_t v___x_2256_; lean_object* v___x_2257_; 
v___x_2254_ = lean_st_ref_get(v___y_2252_);
v_env_2255_ = lean_ctor_get(v___x_2254_, 0);
lean_inc_ref(v_env_2255_);
lean_dec(v___x_2254_);
v___x_2256_ = 0;
v___x_2257_ = l_Lean_Environment_find_x3f(v_env_2255_, v_constName_2246_, v___x_2256_);
lean_dec_ref(v_env_2255_);
if (!lean_is_scalar(v___x_2257_))
{
lean_object* v_val_2260_; uint8_t v_tag_2261_; 
lean_dec(v_constName_2246_);
v_val_2260_ = lean_ctor_get(v___x_2257_, 0);
lean_inc(v_val_2260_);
lean_dec_ref_known(v___x_2257_, 1);
v_tag_2261_ = 0;
struct lean_results_1 _res = {v_val_2260_, v_tag_2261_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0___redArg(v_constName_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__0___boxed(lean_object* v_constName_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
lean_object* v_res_2270_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__0(v_constName_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_, v___y_2267_, v___y_2268_);
v_res_2270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2270_, 0, _res.v0);
}
lean_dec(v___y_2268_);
lean_dec_ref(v___y_2267_);
lean_dec(v___y_2266_);
lean_dec_ref(v___y_2265_);
lean_dec(v___y_2264_);
lean_dec(v___y_2263_);
return v_res_2270_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__0(lean_object* v_struct_2271_, lean_object* v_structName_2272_, lean_object* v_idx_2273_, lean_object* v_a_2274_, lean_object* v_00_u03b1_2275_, lean_object* v_x_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_){
_start:
{
lean_object* v_expr_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2300_; 
v_expr_2284_ = lean_ctor_get(v_struct_2271_, 0);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_struct_2271_);
if (v_isSharedCheck_2300_ == 0)
{
lean_object* v_unused_2301_; 
v_unused_2301_ = lean_ctor_get(v_struct_2271_, 1);
lean_dec(v_unused_2301_);
v___x_2286_ = v_struct_2271_;
v_isShared_2287_ = v_isSharedCheck_2300_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_expr_2284_);
lean_dec(v_struct_2271_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2300_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2292_; 
v___x_2288_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__1);
v___x_2289_ = l_Lean_mkProj(v_structName_2272_, v_idx_2273_, v_expr_2284_);
v___x_2290_ = l_Lean_indentExpr(v___x_2289_);
if (v_isShared_2287_ == 0)
{
lean_ctor_set_tag(v___x_2286_, 8);
lean_ctor_set(v___x_2286_, 1, v___x_2290_);
lean_ctor_set(v___x_2286_, 0, v___x_2288_);
v___x_2292_ = v___x_2286_;
goto v_reusejp_2291_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v___x_2288_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v___x_2290_);
v___x_2292_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2291_;
}
v_reusejp_2291_:
{
lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; 
v___x_2293_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0___closed__3);
v___x_2294_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2292_);
lean_ctor_set(v___x_2294_, 1, v___x_2293_);
v___x_2295_ = l_Lean_indentExpr(v_a_2274_);
v___x_2296_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2296_, 0, v___x_2294_);
lean_ctor_set(v___x_2296_, 1, v___x_2295_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v___x_2296_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_);
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__0___boxed(lean_object* v_struct_2302_, lean_object* v_structName_2303_, lean_object* v_idx_2304_, lean_object* v_a_2305_, lean_object* v_00_u03b1_2306_, lean_object* v_x_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_){
_start:
{
lean_object* v_res_2315_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__0(v_struct_2302_, v_structName_2303_, v_idx_2304_, v_a_2305_, v_00_u03b1_2306_, v_x_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_);
v_res_2315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2315_, 0, _res.v0);
}
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec(v___y_2308_);
return v_res_2315_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1(lean_object* v_a_2316_, lean_object* v_fst_2317_, lean_object* v_struct_2318_, lean_object* v_structName_2319_, uint8_t v_a_2320_, lean_object* v___f_2321_, lean_object* v_snd_2322_, lean_object* v_____r_2323_, lean_object* v_ctorType_2324_, lean_object* v_j_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
if (lean_ptr_tag(v_ctorType_2324_) == 7)
{
lean_object* v_binderType_2333_; lean_object* v_body_2334_; lean_object* v___x_2335_; 
lean_dec(v_snd_2322_);
v_binderType_2333_ = lean_ctor_get(v_ctorType_2324_, 1);
lean_inc_ref(v_binderType_2333_);
v_body_2334_ = lean_ctor_get(v_ctorType_2324_, 2);
lean_inc_ref(v_body_2334_);
lean_dec_ref_known(v_ctorType_2324_, 3);
v___x_2335_ = lean_expr_instantiate_rev_range(v_binderType_2333_, v_j_2325_, v_a_2316_, v_fst_2317_);
lean_dec_ref(v_binderType_2333_);
if (v_a_2320_ == 0)
{
lean_dec_ref(v___f_2321_);
goto v___jp_2336_;
}
else
{
lean_object* v___y_2352_; uint8_t v___y_2353_; 
lean_inc_ref(v___x_2335_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_2335_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_);
v___y_2352_ = _res.v0;
v___y_2353_ = _res.v1;
}
if (v___y_2353_ == 0)
{
uint8_t v___x_2354_; 
v___x_2354_ = lean_unbox(v___y_2352_);
lean_dec(v___y_2352_);
if (v___x_2354_ == 0)
{
lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2355_ = lean_box(0);
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2330_);
lean_inc(v___y_2329_);
lean_inc_ref(v___y_2328_);
lean_inc(v___y_2327_);
lean_inc(v___y_2326_);
v___x_2356_ = lean_apply_9(v___f_2321_, lean_box(0), v___x_2355_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, lean_box(0));
if (lean_ptr_tag(v___x_2356_) == 0)
{
lean_dec_ref_known(v___x_2356_, 1);
goto v___jp_2336_;
}
else
{
lean_object* v_a_2357_; uint8_t v_tag_2358_; 
lean_dec_ref(v___x_2335_);
lean_dec_ref(v_body_2334_);
lean_dec(v_structName_2319_);
lean_dec_ref(v_struct_2318_);
lean_dec(v_fst_2317_);
lean_dec(v_a_2316_);
v_a_2357_ = lean_ctor_get(v___x_2356_, 0);
lean_inc(v_a_2357_);
lean_dec_ref_known(v___x_2356_, 1);
v_tag_2358_ = 1;
struct lean_results_1 _res = {v_a_2357_, v_tag_2358_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2321_);
goto v___jp_2336_;
}
}
else
{
uint8_t v_tag_2359_; 
lean_dec_ref(v___x_2335_);
lean_dec_ref(v_body_2334_);
lean_dec_ref(v___f_2321_);
lean_dec(v_structName_2319_);
lean_dec_ref(v_struct_2318_);
lean_dec(v_fst_2317_);
lean_dec(v_a_2316_);
v_tag_2359_ = 1;
struct lean_results_1 _res = {v___y_2352_, v_tag_2359_};
return _res;
}
}
v___jp_2336_:
{
lean_object* v_expr_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2350_; 
v_expr_2337_ = lean_ctor_get(v_struct_2318_, 0);
v_isSharedCheck_2350_ = !lean_is_exclusive(v_struct_2318_);
if (v_isSharedCheck_2350_ == 0)
{
lean_object* v_unused_2351_; 
v_unused_2351_ = lean_ctor_get(v_struct_2318_, 1);
lean_dec(v_unused_2351_);
v___x_2339_ = v_struct_2318_;
v_isShared_2340_ = v_isSharedCheck_2350_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_expr_2337_);
lean_dec(v_struct_2318_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2350_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2344_; 
v___x_2341_ = l_Lean_Expr_proj___override(v_structName_2319_, v_a_2316_, v_expr_2337_);
v___x_2342_ = lean_array_push(v_fst_2317_, v___x_2341_);
lean_inc(v_j_2325_);
if (v_isShared_2340_ == 0)
{
lean_ctor_set(v___x_2339_, 1, v___x_2335_);
lean_ctor_set(v___x_2339_, 0, v_j_2325_);
v___x_2344_ = v___x_2339_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v_j_2325_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v___x_2335_);
v___x_2344_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; uint8_t v_tag_2348_; 
v___x_2345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2342_);
lean_ctor_set(v___x_2345_, 1, v___x_2344_);
v___x_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2346_, 0, v_body_2334_);
lean_ctor_set(v___x_2346_, 1, v___x_2345_);
v___x_2347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
v_tag_2348_ = 0;
struct lean_results_1 _res = {v___x_2347_, v_tag_2348_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
lean_dec(v_structName_2319_);
lean_dec_ref(v_struct_2318_);
lean_dec(v_a_2316_);
v___x_2360_ = lean_box(0);
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2330_);
lean_inc(v___y_2329_);
lean_inc_ref(v___y_2328_);
lean_inc(v___y_2327_);
lean_inc(v___y_2326_);
v___x_2361_ = lean_apply_9(v___f_2321_, lean_box(0), v___x_2360_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, lean_box(0));
if (lean_ptr_tag(v___x_2361_) == 0)
{
lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2372_; 
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2372_ == 0)
{
lean_object* v_unused_2373_; 
v_unused_2373_ = lean_ctor_get(v___x_2361_, 0);
lean_dec(v_unused_2373_);
v___x_2363_ = v___x_2361_;
v_isShared_2364_ = v_isSharedCheck_2372_;
goto v_resetjp_2362_;
}
else
{
lean_dec(v___x_2361_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2372_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2369_; 
lean_inc(v_j_2325_);
v___x_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2365_, 0, v_j_2325_);
lean_ctor_set(v___x_2365_, 1, v_snd_2322_);
v___x_2366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2366_, 0, v_fst_2317_);
lean_ctor_set(v___x_2366_, 1, v___x_2365_);
v___x_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2367_, 0, v_ctorType_2324_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
if (v_isShared_2364_ == 0)
{
lean_ctor_set_tag(v___x_2363_, 1);
lean_ctor_set(v___x_2363_, 0, v___x_2367_);
v___x_2369_ = v___x_2363_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2367_);
v___x_2369_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
uint8_t v_tag_2370_; 
v_tag_2370_ = 0;
struct lean_results_1 _res = {v___x_2369_, v_tag_2370_};
return _res;
}
}
}
else
{
lean_object* v_a_2374_; uint8_t v_tag_2375_; 
lean_dec_ref(v_ctorType_2324_);
lean_dec(v_snd_2322_);
lean_dec(v_fst_2317_);
v_a_2374_ = lean_ctor_get(v___x_2361_, 0);
lean_inc(v_a_2374_);
lean_dec_ref_known(v___x_2361_, 1);
v_tag_2375_ = 1;
struct lean_results_1 _res = {v_a_2374_, v_tag_2375_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_a_2376_ = _args[0];
lean_object* v_fst_2377_ = _args[1];
lean_object* v_struct_2378_ = _args[2];
lean_object* v_structName_2379_ = _args[3];
lean_object* v_a_2380_ = _args[4];
lean_object* v___f_2381_ = _args[5];
lean_object* v_snd_2382_ = _args[6];
lean_object* v_____r_2383_ = _args[7];
lean_object* v_ctorType_2384_ = _args[8];
lean_object* v_j_2385_ = _args[9];
lean_object* v___y_2386_ = _args[10];
lean_object* v___y_2387_ = _args[11];
lean_object* v___y_2388_ = _args[12];
lean_object* v___y_2389_ = _args[13];
lean_object* v___y_2390_ = _args[14];
lean_object* v___y_2391_ = _args[15];
lean_object* v___y_2392_ = _args[16];
_start:
{
uint8_t v_a_17682__boxed_2393_; lean_object* v_res_2394_; 
v_a_17682__boxed_2393_ = lean_unbox(v_a_2380_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1(v_a_2376_, v_fst_2377_, v_struct_2378_, v_structName_2379_, v_a_17682__boxed_2393_, v___f_2381_, v_snd_2382_, v_____r_2383_, v_ctorType_2384_, v_j_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_);
v_res_2394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2394_, 0, _res.v0);
}
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
lean_dec(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec(v_j_2385_);
return v_res_2394_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg(lean_object* v_upperBound_2395_, lean_object* v_struct_2396_, lean_object* v_structName_2397_, uint8_t v_a_2398_, lean_object* v_idx_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_b_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v___y_2411_; uint8_t v___x_2422_; 
v___x_2422_ = lean_nat_dec_le(v_a_2401_, v_upperBound_2395_);
if (v___x_2422_ == 0)
{
uint8_t v_tag_2423_; 
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_idx_2399_);
lean_dec(v_structName_2397_);
lean_dec_ref(v_struct_2396_);
v_tag_2423_ = 0;
struct lean_results_1 _res = {v_b_2402_, v_tag_2423_};
return _res;
}
else
{
lean_object* v_snd_2424_; lean_object* v_snd_2425_; lean_object* v_fst_2426_; lean_object* v_fst_2427_; lean_object* v_fst_2428_; lean_object* v_snd_2429_; lean_object* v___f_2430_; uint8_t v___x_2431_; 
v_snd_2424_ = lean_ctor_get(v_b_2402_, 1);
lean_inc(v_snd_2424_);
v_snd_2425_ = lean_ctor_get(v_snd_2424_, 1);
lean_inc(v_snd_2425_);
v_fst_2426_ = lean_ctor_get(v_b_2402_, 0);
lean_inc(v_fst_2426_);
lean_dec_ref(v_b_2402_);
v_fst_2427_ = lean_ctor_get(v_snd_2424_, 0);
lean_inc(v_fst_2427_);
lean_dec(v_snd_2424_);
v_fst_2428_ = lean_ctor_get(v_snd_2425_, 0);
lean_inc(v_fst_2428_);
v_snd_2429_ = lean_ctor_get(v_snd_2425_, 1);
lean_inc(v_snd_2429_);
lean_dec(v_snd_2425_);
lean_inc_ref(v_a_2400_);
lean_inc(v_idx_2399_);
lean_inc(v_structName_2397_);
lean_inc_ref(v_struct_2396_);
v___f_2430_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__0___boxed), 13, 4);
lean_closure_set(v___f_2430_, 0, v_struct_2396_);
lean_closure_set(v___f_2430_, 1, v_structName_2397_);
lean_closure_set(v___f_2430_, 2, v_idx_2399_);
lean_closure_set(v___f_2430_, 3, v_a_2400_);
v___x_2431_ = l_Lean_Expr_isForall(v_fst_2426_);
if (v___x_2431_ == 0)
{
lean_object* v___x_2432_; lean_object* v___x_2433_; 
v___x_2432_ = lean_expr_instantiate_rev_range(v_fst_2426_, v_fst_2428_, v_a_2401_, v_fst_2427_);
lean_dec(v_fst_2428_);
lean_dec(v_fst_2426_);
v___x_2433_ = lean_whnf(v___x_2432_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_);
if (lean_ptr_tag(v___x_2433_) == 0)
{
lean_object* v_a_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; 
v_a_2434_ = lean_ctor_get(v___x_2433_, 0);
lean_inc(v_a_2434_);
lean_dec_ref_known(v___x_2433_, 1);
v___x_2435_ = lean_box(0);
lean_inc(v_structName_2397_);
lean_inc_ref(v_struct_2396_);
lean_inc(v_a_2401_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1(v_a_2401_, v_fst_2427_, v_struct_2396_, v_structName_2397_, v_a_2398_, v___f_2430_, v_snd_2429_, v___x_2435_, v_a_2434_, v_a_2401_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_);
v___x_2436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2436_, 0, _res.v0);
}
v___y_2411_ = v___x_2436_;
goto v___jp_2410_;
}
else
{
lean_object* v_a_2437_; uint8_t v_tag_2438_; 
lean_dec_ref(v___f_2430_);
lean_dec(v_snd_2429_);
lean_dec(v_fst_2427_);
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_idx_2399_);
lean_dec(v_structName_2397_);
lean_dec_ref(v_struct_2396_);
v_a_2437_ = lean_ctor_get(v___x_2433_, 0);
lean_inc(v_a_2437_);
lean_dec_ref_known(v___x_2433_, 1);
v_tag_2438_ = 1;
struct lean_results_1 _res = {v_a_2437_, v_tag_2438_};
return _res;
}
}
else
{
lean_object* v___x_2439_; lean_object* v___x_2440_; 
v___x_2439_ = lean_box(0);
lean_inc(v_structName_2397_);
lean_inc_ref(v_struct_2396_);
lean_inc(v_a_2401_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___lam__1(v_a_2401_, v_fst_2427_, v_struct_2396_, v_structName_2397_, v_a_2398_, v___f_2430_, v_snd_2429_, v___x_2439_, v_fst_2426_, v_fst_2428_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_);
v___x_2440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2440_, 0, _res.v0);
}
lean_dec(v_fst_2428_);
v___y_2411_ = v___x_2440_;
goto v___jp_2410_;
}
}
v___jp_2410_:
{
if (lean_ptr_tag(v___y_2411_) == 0)
{
lean_object* v_a_2412_; 
v_a_2412_ = lean_ctor_get(v___y_2411_, 0);
lean_inc(v_a_2412_);
lean_dec_ref_known(v___y_2411_, 1);
if (lean_obj_tag(v_a_2412_) == 0)
{
lean_object* v_a_2413_; uint8_t v_tag_2414_; 
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_idx_2399_);
lean_dec(v_structName_2397_);
lean_dec_ref(v_struct_2396_);
v_a_2413_ = lean_ctor_get(v_a_2412_, 0);
lean_inc(v_a_2413_);
lean_dec_ref_known(v_a_2412_, 1);
v_tag_2414_ = 0;
struct lean_results_1 _res = {v_a_2413_, v_tag_2414_};
return _res;
}
else
{
lean_object* v_a_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v_a_2415_ = lean_ctor_get(v_a_2412_, 0);
lean_inc(v_a_2415_);
lean_dec_ref_known(v_a_2412_, 1);
v___x_2416_ = lean_unsigned_to_nat(1u);
v___x_2417_ = lean_nat_add(v_a_2401_, v___x_2416_);
lean_dec(v_a_2401_);
v_a_2401_ = v___x_2417_;
v_b_2402_ = v_a_2415_;
goto _start;
}
}
else
{
lean_object* v_a_2420_; uint8_t v_tag_2421_; 
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_idx_2399_);
lean_dec(v_structName_2397_);
lean_dec_ref(v_struct_2396_);
v_a_2420_ = lean_ctor_get(v___y_2411_, 0);
lean_inc(v_a_2420_);
lean_dec_ref_known(v___y_2411_, 1);
v_tag_2421_ = 1;
struct lean_results_1 _res = {v_a_2420_, v_tag_2421_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg___boxed(lean_object* v_upperBound_2441_, lean_object* v_struct_2442_, lean_object* v_structName_2443_, lean_object* v_a_2444_, lean_object* v_idx_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_b_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
uint8_t v_a_17807__boxed_2456_; lean_object* v_res_2457_; 
v_a_17807__boxed_2456_ = lean_unbox(v_a_2444_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg(v_upperBound_2441_, v_struct_2442_, v_structName_2443_, v_a_17807__boxed_2456_, v_idx_2445_, v_a_2446_, v_a_2447_, v_b_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_);
v_res_2457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2457_, 0, _res.v0);
}
lean_dec(v___y_2454_);
lean_dec_ref(v___y_2453_);
lean_dec(v___y_2452_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec(v_upperBound_2441_);
return v_res_2457_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2460_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__1));
v___x_2461_ = lean_unsigned_to_nat(18u);
v___x_2462_ = lean_unsigned_to_nat(2017u);
v___x_2463_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__0));
v___x_2464_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp___closed__0));
v___x_2465_ = l_mkPanicMessageWithDecl(v___x_2464_, v___x_2463_, v___x_2462_, v___x_2461_, v___x_2460_);
return v___x_2465_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__3(void){
_start:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2466_ = lean_obj_once(&l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2, &l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2_once, _init_l_Lean_Meta_LetToHave_instInhabitedResult_default___closed__2);
v___x_2467_ = lean_unsigned_to_nat(0u);
v___x_2468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
lean_ctor_set(v___x_2468_, 1, v___x_2466_);
return v___x_2468_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__4(void){
_start:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; 
v___x_2469_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__3);
v___x_2470_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2470_);
lean_ctor_set(v___x_2471_, 1, v___x_2469_);
return v___x_2471_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj(lean_object* v_e_2472_, lean_object* v_structName_2473_, lean_object* v_idx_2474_, lean_object* v_struct_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_){
_start:
{
lean_object* v___y_2484_; lean_object* v___y_2489_; lean_object* v___y_2490_; uint8_t v___x_2494_; 
v___x_2494_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_2476_);
if (v___x_2494_ == 0)
{
lean_dec(v_idx_2474_);
lean_dec(v_structName_2473_);
if (lean_ptr_tag(v_e_2472_) == 11)
{
lean_object* v_expr_2495_; lean_object* v_typeName_2496_; lean_object* v_idx_2497_; lean_object* v_struct_2498_; size_t v___x_2499_; size_t v___x_2500_; uint8_t v___x_2501_; 
v_expr_2495_ = lean_ctor_get(v_struct_2475_, 0);
lean_inc_ref(v_expr_2495_);
lean_dec_ref(v_struct_2475_);
v_typeName_2496_ = lean_ctor_get(v_e_2472_, 0);
v_idx_2497_ = lean_ctor_get(v_e_2472_, 1);
v_struct_2498_ = lean_ctor_get(v_e_2472_, 2);
v___x_2499_ = lean_ptr_addr(v_struct_2498_);
v___x_2500_ = lean_ptr_addr(v_expr_2495_);
v___x_2501_ = lean_usize_dec_eq(v___x_2499_, v___x_2500_);
if (v___x_2501_ == 0)
{
lean_object* v___x_2502_; 
lean_inc(v_idx_2497_);
lean_inc(v_typeName_2496_);
lean_dec_ref_known(v_e_2472_, 3);
v___x_2502_ = l_Lean_Expr_proj___override(v_typeName_2496_, v_idx_2497_, v_expr_2495_);
v___y_2484_ = v___x_2502_;
goto v___jp_2483_;
}
else
{
lean_dec_ref(v_expr_2495_);
v___y_2484_ = v_e_2472_;
goto v___jp_2483_;
}
}
else
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
lean_dec_ref(v_struct_2475_);
lean_dec_ref(v_e_2472_);
v___x_2503_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2);
v___x_2504_ = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(v___x_2503_);
v___y_2484_ = v___x_2504_;
goto v___jp_2483_;
}
}
else
{
lean_object* v___y_2505_; uint8_t v___y_2506_; 
lean_inc_ref(v_struct_2475_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_struct_2475_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
v___y_2505_ = _res.v0;
v___y_2506_ = _res.v1;
}
if (v___y_2506_ == 0)
{
lean_object* v___x_2507_; 
v___x_2507_ = lean_whnf(v___y_2505_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
if (lean_ptr_tag(v___x_2507_) == 0)
{
lean_object* v_a_2508_; lean_object* v___y_2509_; uint8_t v___y_2510_; 
v_a_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc_n(v_a_2508_, 2);
lean_dec_ref_known(v___x_2507_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_2508_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
v___y_2509_ = _res.v0;
v___y_2510_ = _res.v1;
}
if (v___y_2510_ == 0)
{
lean_object* v___x_2511_; 
v___x_2511_ = l_Lean_Expr_getAppFn(v_a_2508_);
if (lean_ptr_tag(v___x_2511_) == 4)
{
lean_object* v_declName_2512_; lean_object* v_us_2513_; lean_object* v___x_2514_; lean_object* v_env_2519_; uint8_t v___x_2520_; lean_object* v___x_2521_; 
v_declName_2512_ = lean_ctor_get(v___x_2511_, 0);
lean_inc(v_declName_2512_);
v_us_2513_ = lean_ctor_get(v___x_2511_, 1);
lean_inc(v_us_2513_);
lean_dec_ref_known(v___x_2511_, 2);
v___x_2514_ = lean_st_ref_get(v_a_2481_);
v_env_2519_ = lean_ctor_get(v___x_2514_, 0);
lean_inc_ref(v_env_2519_);
lean_dec(v___x_2514_);
v___x_2520_ = 0;
v___x_2521_ = l_Lean_Environment_find_x3f(v_env_2519_, v_declName_2512_, v___x_2520_);
lean_dec(v_declName_2512_);
lean_dec_ref(v_env_2519_);
if (!lean_is_scalar(v___x_2521_))
{
lean_object* v_val_2525_; 
v_val_2525_ = lean_ctor_get(v___x_2521_, 0);
lean_inc(v_val_2525_);
lean_dec_ref_known(v___x_2521_, 1);
if (lean_obj_tag(v_val_2525_) == 5)
{
lean_object* v_val_2526_; lean_object* v_ctors_2527_; 
v_val_2526_ = lean_ctor_get(v_val_2525_, 0);
lean_inc_ref(v_val_2526_);
lean_dec_ref_known(v_val_2525_, 1);
v_ctors_2527_ = lean_ctor_get(v_val_2526_, 4);
lean_inc(v_ctors_2527_);
if (lean_obj_tag(v_ctors_2527_) == 1)
{
lean_object* v_tail_2528_; 
v_tail_2528_ = lean_ctor_get(v_ctors_2527_, 1);
if (lean_obj_tag(v_tail_2528_) == 0)
{
lean_object* v_toConstantVal_2529_; lean_object* v_numParams_2530_; lean_object* v_numIndices_2531_; lean_object* v_head_2532_; lean_object* v___x_2534_; uint8_t v_isShared_2535_; uint8_t v_isSharedCheck_2616_; 
v_toConstantVal_2529_ = lean_ctor_get(v_val_2526_, 0);
lean_inc_ref(v_toConstantVal_2529_);
v_numParams_2530_ = lean_ctor_get(v_val_2526_, 1);
lean_inc(v_numParams_2530_);
v_numIndices_2531_ = lean_ctor_get(v_val_2526_, 2);
lean_inc(v_numIndices_2531_);
lean_dec_ref(v_val_2526_);
v_head_2532_ = lean_ctor_get(v_ctors_2527_, 0);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_ctors_2527_);
if (v_isSharedCheck_2616_ == 0)
{
lean_object* v_unused_2617_; 
v_unused_2617_ = lean_ctor_get(v_ctors_2527_, 1);
lean_dec(v_unused_2617_);
v___x_2534_ = v_ctors_2527_;
v_isShared_2535_ = v_isSharedCheck_2616_;
goto v_resetjp_2533_;
}
else
{
lean_inc(v_head_2532_);
lean_dec(v_ctors_2527_);
v___x_2534_ = lean_box(0);
v_isShared_2535_ = v_isSharedCheck_2616_;
goto v_resetjp_2533_;
}
v_resetjp_2533_:
{
lean_object* v___y_2536_; uint8_t v___y_2537_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__0(v_head_2532_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
v___y_2536_ = _res.v0;
v___y_2537_ = _res.v1;
}
if (v___y_2537_ == 0)
{
if (lean_obj_tag(v___y_2536_) == 6)
{
lean_object* v_val_2538_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___y_2542_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v_name_2606_; uint8_t v___x_2607_; 
v_val_2538_ = lean_ctor_get(v___y_2536_, 0);
lean_inc_ref(v_val_2538_);
lean_dec_ref_known(v___y_2536_, 1);
v_name_2606_ = lean_ctor_get(v_toConstantVal_2529_, 0);
lean_inc(v_name_2606_);
lean_dec_ref(v_toConstantVal_2529_);
v___x_2607_ = lean_name_eq(v_name_2606_, v_structName_2473_);
lean_dec(v_name_2606_);
if (v___x_2607_ == 0)
{
lean_object* v___x_2608_; lean_object* v___y_2609_; uint8_t v___y_2610_; uint8_t v_tag_2611_; 
lean_dec_ref(v_val_2538_);
lean_del_object(v___x_2534_);
lean_dec(v_numIndices_2531_);
lean_dec(v_numParams_2530_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
v___x_2608_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2608_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
v___y_2609_ = _res.v0;
v___y_2610_ = _res.v1;
}
v_tag_2611_ = 1;
struct lean_results_1 _res = {v___y_2609_, v_tag_2611_};
return _res;
}
else
{
v___y_2596_ = v_a_2476_;
v___y_2597_ = v_a_2477_;
v___y_2598_ = v_a_2478_;
v___y_2599_ = v_a_2479_;
v___y_2600_ = v_a_2480_;
v___y_2601_ = v_a_2481_;
goto v___jp_2595_;
}
v___jp_2539_:
{
lean_object* v_toConstantVal_2547_; lean_object* v_name_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v_toConstantVal_2547_ = lean_ctor_get(v_val_2538_, 0);
lean_inc_ref(v_toConstantVal_2547_);
lean_dec_ref(v_val_2538_);
v_name_2548_ = lean_ctor_get(v_toConstantVal_2547_, 0);
lean_inc(v_name_2548_);
lean_dec_ref(v_toConstantVal_2547_);
v___x_2549_ = l_Lean_mkConst(v_name_2548_, v_us_2513_);
v___x_2550_ = lean_unsigned_to_nat(0u);
v___x_2551_ = l_Array_toSubarray___redArg(v___y_2540_, v___x_2550_, v_numParams_2530_);
v___x_2552_ = l_Subarray_copy___redArg(v___x_2551_);
v___x_2553_ = l_Lean_mkAppN(v___x_2549_, v___x_2552_);
lean_dec_ref(v___x_2552_);
v___x_2554_ = lean_infer_type(v___x_2553_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
if (lean_ptr_tag(v___x_2554_) == 0)
{
lean_object* v_a_2555_; lean_object* v___x_2556_; lean_object* v___x_2558_; 
v_a_2555_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_a_2555_);
lean_dec_ref_known(v___x_2554_, 1);
v___x_2556_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__4, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__4_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__4);
if (v_isShared_2535_ == 0)
{
lean_ctor_set_tag(v___x_2534_, 0);
lean_ctor_set(v___x_2534_, 1, v___x_2556_);
lean_ctor_set(v___x_2534_, 0, v_a_2555_);
v___x_2558_ = v___x_2534_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_a_2555_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v___x_2556_);
v___x_2558_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
uint8_t v___x_2559_; lean_object* v___y_2560_; uint8_t v___y_2561_; 
v___x_2559_ = lean_unbox(v___y_2509_);
lean_dec(v___y_2509_);
lean_inc_ref(v_struct_2475_);
lean_inc(v_idx_2474_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg(v_idx_2474_, v_struct_2475_, v_structName_2473_, v___x_2559_, v_idx_2474_, v_a_2508_, v___x_2550_, v___x_2558_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
v___y_2560_ = _res.v0;
v___y_2561_ = _res.v1;
}
lean_dec(v_idx_2474_);
if (v___y_2561_ == 0)
{
lean_object* v_snd_2562_; lean_object* v_snd_2563_; lean_object* v_snd_2564_; lean_object* v_expr_2565_; lean_object* v___x_2566_; 
v_snd_2562_ = lean_ctor_get(v___y_2560_, 1);
lean_inc(v_snd_2562_);
lean_dec(v___y_2560_);
v_snd_2563_ = lean_ctor_get(v_snd_2562_, 1);
lean_inc(v_snd_2563_);
lean_dec(v_snd_2562_);
v_snd_2564_ = lean_ctor_get(v_snd_2563_, 1);
lean_inc(v_snd_2564_);
lean_dec(v_snd_2563_);
v_expr_2565_ = lean_ctor_get(v_struct_2475_, 0);
lean_inc_ref(v_expr_2565_);
lean_dec_ref(v_struct_2475_);
v___x_2566_ = l_Lean_Expr_cleanupAnnotations(v_snd_2564_);
lean_dec(v_snd_2564_);
if (lean_ptr_tag(v_e_2472_) == 11)
{
lean_object* v_typeName_2567_; lean_object* v_idx_2568_; lean_object* v_struct_2569_; size_t v___x_2570_; size_t v___x_2571_; uint8_t v___x_2572_; 
v_typeName_2567_ = lean_ctor_get(v_e_2472_, 0);
v_idx_2568_ = lean_ctor_get(v_e_2472_, 1);
v_struct_2569_ = lean_ctor_get(v_e_2472_, 2);
v___x_2570_ = lean_ptr_addr(v_struct_2569_);
v___x_2571_ = lean_ptr_addr(v_expr_2565_);
v___x_2572_ = lean_usize_dec_eq(v___x_2570_, v___x_2571_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; 
lean_inc(v_idx_2568_);
lean_inc(v_typeName_2567_);
lean_dec_ref_known(v_e_2472_, 3);
v___x_2573_ = l_Lean_Expr_proj___override(v_typeName_2567_, v_idx_2568_, v_expr_2565_);
v___y_2489_ = v___x_2566_;
v___y_2490_ = v___x_2573_;
goto v___jp_2488_;
}
else
{
lean_dec_ref(v_expr_2565_);
v___y_2489_ = v___x_2566_;
v___y_2490_ = v_e_2472_;
goto v___jp_2488_;
}
}
else
{
lean_object* v___x_2574_; lean_object* v___x_2575_; 
lean_dec_ref(v_expr_2565_);
lean_dec_ref(v_e_2472_);
v___x_2574_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___closed__2);
v___x_2575_ = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(v___x_2574_);
v___y_2489_ = v___x_2566_;
v___y_2490_ = v___x_2575_;
goto v___jp_2488_;
}
}
else
{
uint8_t v_tag_2576_; 
lean_dec_ref(v_struct_2475_);
lean_dec_ref(v_e_2472_);
v_tag_2576_ = 1;
struct lean_results_1 _res = {v___y_2560_, v_tag_2576_};
return _res;
}
}
}
else
{
lean_object* v_a_2578_; uint8_t v_tag_2579_; 
lean_del_object(v___x_2534_);
lean_dec(v___y_2509_);
lean_dec(v_a_2508_);
lean_dec_ref(v_struct_2475_);
lean_dec(v_idx_2474_);
lean_dec(v_structName_2473_);
lean_dec_ref(v_e_2472_);
v_a_2578_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_a_2578_);
lean_dec_ref_known(v___x_2554_, 1);
v_tag_2579_ = 1;
struct lean_results_1 _res = {v_a_2578_, v_tag_2579_};
return _res;
}
}
v___jp_2580_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; uint8_t v___x_2590_; 
v___x_2588_ = lean_nat_add(v_numParams_2530_, v_numIndices_2531_);
lean_dec(v_numIndices_2531_);
v___x_2589_ = lean_array_get_size(v___y_2587_);
v___x_2590_ = lean_nat_dec_eq(v___x_2588_, v___x_2589_);
lean_dec(v___x_2588_);
if (v___x_2590_ == 0)
{
lean_object* v___x_2591_; lean_object* v___y_2592_; uint8_t v___y_2593_; uint8_t v_tag_2594_; 
lean_dec_ref(v___y_2587_);
lean_dec_ref(v_val_2538_);
lean_del_object(v___x_2534_);
lean_dec(v_numParams_2530_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
v___x_2591_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2591_, v___y_2585_, v___y_2582_, v___y_2584_, v___y_2581_, v___y_2583_, v___y_2586_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
v_tag_2594_ = 1;
struct lean_results_1 _res = {v___y_2592_, v_tag_2594_};
return _res;
}
else
{
v___y_2540_ = v___y_2587_;
v___y_2541_ = v___y_2585_;
v___y_2542_ = v___y_2582_;
v___y_2543_ = v___y_2584_;
v___y_2544_ = v___y_2581_;
v___y_2545_ = v___y_2583_;
v___y_2546_ = v___y_2586_;
goto v___jp_2539_;
}
}
v___jp_2595_:
{
uint8_t v___x_2602_; 
v___x_2602_ = l_Lean_Expr_isApp(v_a_2508_);
if (v___x_2602_ == 0)
{
lean_object* v___x_2603_; 
v___x_2603_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
v___y_2581_ = v___y_2599_;
v___y_2582_ = v___y_2597_;
v___y_2583_ = v___y_2600_;
v___y_2584_ = v___y_2598_;
v___y_2585_ = v___y_2596_;
v___y_2586_ = v___y_2601_;
v___y_2587_ = v___x_2603_;
goto v___jp_2580_;
}
else
{
lean_object* v___x_2604_; lean_object* v___x_2605_; 
v___x_2604_ = l_Lean_Expr_getAppNumArgs(v_a_2508_);
v___x_2605_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2604_, v_a_2508_);
lean_dec(v___x_2604_);
v___y_2581_ = v___y_2599_;
v___y_2582_ = v___y_2597_;
v___y_2583_ = v___y_2600_;
v___y_2584_ = v___y_2598_;
v___y_2585_ = v___y_2596_;
v___y_2586_ = v___y_2601_;
v___y_2587_ = v___x_2605_;
goto v___jp_2580_;
}
}
}
else
{
lean_object* v___x_2612_; 
lean_dec(v___y_2536_);
lean_del_object(v___x_2534_);
lean_dec(v_numIndices_2531_);
lean_dec(v_numParams_2530_);
lean_dec_ref(v_toConstantVal_2529_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
v___x_2612_ = lean_box(0);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2612_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
}
}
else
{
uint8_t v_tag_2615_; 
lean_del_object(v___x_2534_);
lean_dec(v_numIndices_2531_);
lean_dec(v_numParams_2530_);
lean_dec_ref(v_toConstantVal_2529_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec(v_a_2508_);
lean_dec_ref(v_struct_2475_);
lean_dec(v_idx_2474_);
lean_dec(v_structName_2473_);
lean_dec_ref(v_e_2472_);
v_tag_2615_ = 1;
struct lean_results_1 _res = {v___y_2536_, v_tag_2615_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_ctors_2527_, 2);
lean_dec_ref(v_val_2526_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
goto v___jp_2515_;
}
}
else
{
lean_dec(v_ctors_2527_);
lean_dec_ref(v_val_2526_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
goto v___jp_2515_;
}
}
else
{
lean_object* v___x_2618_; 
lean_dec(v_val_2525_);
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
v___x_2618_ = lean_box(0);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2618_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
}
}
else
{
lean_object* v___x_2522_; 
lean_dec(v_us_2513_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
v___x_2522_ = lean_box(0);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2522_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
}
v___jp_2515_:
{
lean_object* v___x_2516_; 
v___x_2516_ = lean_box(0);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2516_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
}
}
else
{
lean_object* v___x_2621_; 
lean_dec_ref(v___x_2511_);
lean_dec(v___y_2509_);
lean_dec_ref(v_e_2472_);
v___x_2621_ = lean_box(0);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___lam__0(v_struct_2475_, v_structName_2473_, v_idx_2474_, v_a_2508_, lean_box(0), v___x_2621_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
}
}
else
{
uint8_t v_tag_2624_; 
lean_dec(v_a_2508_);
lean_dec_ref(v_struct_2475_);
lean_dec(v_idx_2474_);
lean_dec(v_structName_2473_);
lean_dec_ref(v_e_2472_);
v_tag_2624_ = 1;
struct lean_results_1 _res = {v___y_2509_, v_tag_2624_};
return _res;
}
}
else
{
lean_object* v_a_2625_; uint8_t v_tag_2626_; 
lean_dec_ref(v_struct_2475_);
lean_dec(v_idx_2474_);
lean_dec(v_structName_2473_);
lean_dec_ref(v_e_2472_);
v_a_2625_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_a_2625_);
lean_dec_ref_known(v___x_2507_, 1);
v_tag_2626_ = 1;
struct lean_results_1 _res = {v_a_2625_, v_tag_2626_};
return _res;
}
}
else
{
uint8_t v_tag_2627_; 
lean_dec_ref(v_struct_2475_);
lean_dec(v_idx_2474_);
lean_dec(v_structName_2473_);
lean_dec_ref(v_e_2472_);
v_tag_2627_ = 1;
struct lean_results_1 _res = {v___y_2505_, v_tag_2627_};
return _res;
}
}
v___jp_2483_:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; uint8_t v_tag_2487_; 
v___x_2485_ = lean_box(0);
v___x_2486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2486_, 0, v___y_2484_);
lean_ctor_set(v___x_2486_, 1, v___x_2485_);
v_tag_2487_ = 0;
struct lean_results_1 _res = {v___x_2486_, v_tag_2487_};
return _res;
}
v___jp_2488_:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; uint8_t v_tag_2493_; 
v___x_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2491_, 0, v___y_2489_);
v___x_2492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2492_, 0, v___y_2490_);
lean_ctor_set(v___x_2492_, 1, v___x_2491_);
v_tag_2493_ = 0;
struct lean_results_1 _res = {v___x_2492_, v_tag_2493_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj___boxed(lean_object* v_e_2628_, lean_object* v_structName_2629_, lean_object* v_idx_2630_, lean_object* v_struct_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_){
_start:
{
lean_object* v_res_2639_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj(v_e_2628_, v_structName_2629_, v_idx_2630_, v_struct_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_);
v_res_2639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2639_, 0, _res.v0);
}
lean_dec(v_a_2637_);
lean_dec_ref(v_a_2636_);
lean_dec(v_a_2635_);
lean_dec_ref(v_a_2634_);
lean_dec(v_a_2633_);
lean_dec(v_a_2632_);
return v_res_2639_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1(lean_object* v_upperBound_2640_, lean_object* v_struct_2641_, lean_object* v_structName_2642_, uint8_t v_a_2643_, lean_object* v_idx_2644_, lean_object* v_a_2645_, lean_object* v_inst_2646_, lean_object* v_R_2647_, lean_object* v_a_2648_, lean_object* v_b_2649_, lean_object* v_c_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___redArg(v_upperBound_2640_, v_struct_2641_, v_structName_2642_, v_a_2643_, v_idx_2644_, v_a_2645_, v_a_2648_, v_b_2649_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_, v___y_2656_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_2660_ = _args[0];
lean_object* v_struct_2661_ = _args[1];
lean_object* v_structName_2662_ = _args[2];
lean_object* v_a_2663_ = _args[3];
lean_object* v_idx_2664_ = _args[4];
lean_object* v_a_2665_ = _args[5];
lean_object* v_inst_2666_ = _args[6];
lean_object* v_R_2667_ = _args[7];
lean_object* v_a_2668_ = _args[8];
lean_object* v_b_2669_ = _args[9];
lean_object* v_c_2670_ = _args[10];
lean_object* v___y_2671_ = _args[11];
lean_object* v___y_2672_ = _args[12];
lean_object* v___y_2673_ = _args[13];
lean_object* v___y_2674_ = _args[14];
lean_object* v___y_2675_ = _args[15];
lean_object* v___y_2676_ = _args[16];
lean_object* v___y_2677_ = _args[17];
_start:
{
uint8_t v_a_18250__boxed_2678_; lean_object* v_res_2679_; 
v_a_18250__boxed_2678_ = lean_unbox(v_a_2663_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj_spec__1(v_upperBound_2660_, v_struct_2661_, v_structName_2662_, v_a_18250__boxed_2678_, v_idx_2664_, v_a_2665_, v_inst_2666_, v_R_2667_, v_a_2668_, v_b_2669_, v_c_2670_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_, v___y_2676_);
v_res_2679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2679_, 0, _res.v0);
}
lean_dec(v___y_2676_);
lean_dec_ref(v___y_2675_);
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2673_);
lean_dec(v___y_2672_);
lean_dec(v___y_2671_);
lean_dec(v_upperBound_2660_);
return v_res_2679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg(lean_object* v_as_2680_, size_t v_i_2681_, size_t v_stop_2682_, lean_object* v_b_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
uint8_t v___x_2690_; 
v___x_2690_ = lean_usize_dec_eq(v_i_2681_, v_stop_2682_);
if (v___x_2690_ == 0)
{
size_t v___x_2691_; size_t v___x_2692_; lean_object* v___x_2693_; lean_object* v___y_2694_; uint8_t v___y_2695_; 
v___x_2691_ = ((size_t)1ULL);
v___x_2692_ = lean_usize_sub(v_i_2681_, v___x_2691_);
v___x_2693_ = lean_array_uget_borrowed(v_as_2680_, v___x_2692_);
lean_inc(v___x_2693_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v___x_2693_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v___y_2694_ = _res.v0;
v___y_2695_ = _res.v1;
}
if (v___y_2695_ == 0)
{
lean_object* v___x_2696_; lean_object* v___x_2697_; 
v___x_2696_ = l_Lean_Expr_sortLevel_x21(v___y_2694_);
lean_dec(v___y_2694_);
v___x_2697_ = l_Lean_mkLevelIMax_x27(v___x_2696_, v_b_2683_);
v_i_2681_ = v___x_2692_;
v_b_2683_ = v___x_2697_;
goto _start;
}
else
{
uint8_t v_tag_2700_; 
lean_dec(v_b_2683_);
v_tag_2700_ = 1;
struct lean_results_1 _res = {v___y_2694_, v_tag_2700_};
return _res;
}
}
else
{
uint8_t v_tag_2701_; 
v_tag_2701_ = 0;
struct lean_results_1 _res = {v_b_2683_, v_tag_2701_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg___boxed(lean_object* v_as_2702_, lean_object* v_i_2703_, lean_object* v_stop_2704_, lean_object* v_b_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
size_t v_i_boxed_2712_; size_t v_stop_boxed_2713_; lean_object* v_res_2714_; 
v_i_boxed_2712_ = lean_unbox_usize(v_i_2703_);
lean_dec(v_i_2703_);
v_stop_boxed_2713_ = lean_unbox_usize(v_stop_2704_);
lean_dec(v_stop_2704_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg(v_as_2702_, v_i_boxed_2712_, v_stop_boxed_2713_, v_b_2705_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_);
v_res_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2714_, 0, _res.v0);
}
lean_dec(v___y_2710_);
lean_dec_ref(v___y_2709_);
lean_dec(v___y_2708_);
lean_dec_ref(v___y_2707_);
lean_dec(v___y_2706_);
lean_dec_ref(v_as_2702_);
return v_res_2714_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__3(void){
_start:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2718_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__2));
v___x_2719_ = lean_unsigned_to_nat(14u);
v___x_2720_ = lean_unsigned_to_nat(22u);
v___x_2721_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__1));
v___x_2722_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__0));
v___x_2723_ = l_mkPanicMessageWithDecl(v___x_2722_, v___x_2721_, v___x_2720_, v___x_2719_, v___x_2718_);
return v___x_2723_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize(lean_object* v_fvars_2724_, lean_object* v_doms_2725_, lean_object* v_body_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_){
_start:
{
lean_object* v_lctx_2734_; lean_object* v_expr_2735_; uint8_t v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; lean_object* v_a_2740_; uint8_t v___x_2745_; 
v_lctx_2734_ = lean_ctor_get(v_a_2729_, 2);
v_expr_2735_ = lean_ctor_get(v_body_2726_, 0);
v___x_2736_ = 1;
v___x_2737_ = 0;
v___x_2738_ = l_Lean_LocalContext_mkForall(v_lctx_2734_, v_fvars_2724_, v_expr_2735_, v___x_2736_, v___x_2737_);
v___x_2745_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_2727_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2754_; 
v_isSharedCheck_2754_ = !lean_is_exclusive(v_body_2726_);
if (v_isSharedCheck_2754_ == 0)
{
lean_object* v_unused_2755_; lean_object* v_unused_2756_; 
v_unused_2755_ = lean_ctor_get(v_body_2726_, 1);
lean_dec(v_unused_2755_);
v_unused_2756_ = lean_ctor_get(v_body_2726_, 0);
lean_dec(v_unused_2756_);
v___x_2747_ = v_body_2726_;
v_isShared_2748_ = v_isSharedCheck_2754_;
goto v_resetjp_2746_;
}
else
{
lean_dec(v_body_2726_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2754_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2749_; lean_object* v___x_2751_; 
v___x_2749_ = lean_box(0);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 1, v___x_2749_);
lean_ctor_set(v___x_2747_, 0, v___x_2738_);
v___x_2751_ = v___x_2747_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v___x_2738_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v___x_2749_);
v___x_2751_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
uint8_t v_tag_2752_; 
v_tag_2752_ = 0;
struct lean_results_1 _res = {v___x_2751_, v_tag_2752_};
return _res;
}
}
}
else
{
lean_object* v___y_2757_; uint8_t v___y_2758_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType(v_body_2726_, v_a_2727_, v_a_2728_, v_a_2729_, v_a_2730_, v_a_2731_, v_a_2732_);
v___y_2757_ = _res.v0;
v___y_2758_ = _res.v1;
}
if (v___y_2758_ == 0)
{
lean_object* v___y_2760_; lean_object* v_type_x3f_2770_; 
v_type_x3f_2770_ = lean_ctor_get(v___y_2757_, 1);
lean_inc(v_type_x3f_2770_);
lean_dec(v___y_2757_);
if (!lean_is_scalar(v_type_x3f_2770_))
{
lean_object* v_val_2773_; 
v_val_2773_ = lean_ctor_get(v_type_x3f_2770_, 0);
lean_inc(v_val_2773_);
lean_dec_ref_known(v_type_x3f_2770_, 1);
v___y_2760_ = v_val_2773_;
goto v___jp_2759_;
}
else
{
lean_object* v___x_2771_; lean_object* v___x_2772_; 
v___x_2771_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___closed__3);
v___x_2772_ = l_panic___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp_spec__0(v___x_2771_);
v___y_2760_ = v___x_2772_;
goto v___jp_2759_;
}
v___jp_2759_:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; uint8_t v___x_2764_; 
v___x_2761_ = l_Lean_Expr_sortLevel_x21(v___y_2760_);
lean_dec_ref(v___y_2760_);
v___x_2762_ = lean_array_get_size(v_doms_2725_);
v___x_2763_ = lean_unsigned_to_nat(0u);
v___x_2764_ = lean_nat_dec_lt(v___x_2763_, v___x_2762_);
if (v___x_2764_ == 0)
{
v_a_2740_ = v___x_2761_;
goto v___jp_2739_;
}
else
{
size_t v___x_2765_; size_t v___x_2766_; lean_object* v___y_2767_; uint8_t v___y_2768_; 
v___x_2765_ = lean_usize_of_nat(v___x_2762_);
v___x_2766_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg(v_doms_2725_, v___x_2765_, v___x_2766_, v___x_2761_, v_a_2728_, v_a_2729_, v_a_2730_, v_a_2731_, v_a_2732_);
v___y_2767_ = _res.v0;
v___y_2768_ = _res.v1;
}
if (v___y_2768_ == 0)
{
v_a_2740_ = v___y_2767_;
goto v___jp_2739_;
}
else
{
uint8_t v_tag_2769_; 
lean_dec_ref(v___x_2738_);
v_tag_2769_ = 1;
struct lean_results_1 _res = {v___y_2767_, v_tag_2769_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_2738_);
struct lean_results_1 _res = {v___y_2757_, v___y_2758_};
return _res;
}
}
v___jp_2739_:
{
lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v_tag_2744_; 
v___x_2741_ = l_Lean_Expr_sort___override(v_a_2740_);
v___x_2742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2741_);
v___x_2743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2743_, 0, v___x_2738_);
lean_ctor_set(v___x_2743_, 1, v___x_2742_);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v___x_2743_, v_tag_2744_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___boxed(lean_object* v_fvars_2774_, lean_object* v_doms_2775_, lean_object* v_body_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_){
_start:
{
lean_object* v_res_2784_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize(v_fvars_2774_, v_doms_2775_, v_body_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_);
v_res_2784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2784_, 0, _res.v0);
}
lean_dec(v_a_2782_);
lean_dec_ref(v_a_2781_);
lean_dec(v_a_2780_);
lean_dec_ref(v_a_2779_);
lean_dec(v_a_2778_);
lean_dec(v_a_2777_);
lean_dec_ref(v_doms_2775_);
lean_dec_ref(v_fvars_2774_);
return v_res_2784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0(lean_object* v_as_2785_, size_t v_i_2786_, size_t v_stop_2787_, lean_object* v_b_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___redArg(v_as_2785_, v_i_2786_, v_stop_2787_, v_b_2788_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0___boxed(lean_object* v_as_2798_, lean_object* v_i_2799_, lean_object* v_stop_2800_, lean_object* v_b_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
size_t v_i_boxed_2809_; size_t v_stop_boxed_2810_; lean_object* v_res_2811_; 
v_i_boxed_2809_ = lean_unbox_usize(v_i_2799_);
lean_dec(v_i_2799_);
v_stop_boxed_2810_ = lean_unbox_usize(v_stop_2800_);
lean_dec(v_stop_2800_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize_spec__0(v_as_2798_, v_i_boxed_2809_, v_stop_boxed_2810_, v_b_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_);
v_res_2811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2811_, 0, _res.v0);
}
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec_ref(v_as_2798_);
return v_res_2811_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(lean_object* v_opts_2812_, lean_object* v_opt_2813_){
_start:
{
lean_object* v_name_2814_; lean_object* v_defValue_2815_; lean_object* v_map_2816_; lean_object* v___x_2817_; 
v_name_2814_ = lean_ctor_get(v_opt_2813_, 0);
v_defValue_2815_ = lean_ctor_get(v_opt_2813_, 1);
v_map_2816_ = lean_ctor_get(v_opts_2812_, 0);
v___x_2817_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2816_, v_name_2814_);
if (!lean_is_scalar(v___x_2817_))
{
lean_object* v_val_2819_; 
v_val_2819_ = lean_ctor_get(v___x_2817_, 0);
lean_inc(v_val_2819_);
lean_dec_ref_known(v___x_2817_, 1);
if (lean_obj_tag(v_val_2819_) == 1)
{
uint8_t v_v_2820_; 
v_v_2820_ = lean_ctor_get_uint8(v_val_2819_, 0);
lean_dec_ref_known(v_val_2819_, 0);
return v_v_2820_;
}
else
{
uint8_t v___x_2821_; 
lean_dec(v_val_2819_);
v___x_2821_ = lean_unbox(v_defValue_2815_);
return v___x_2821_;
}
}
else
{
uint8_t v___x_2818_; 
v___x_2818_ = lean_unbox(v_defValue_2815_);
return v___x_2818_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5___boxed(lean_object* v_opts_2822_, lean_object* v_opt_2823_){
_start:
{
uint8_t v_res_2824_; lean_object* v_r_2825_; 
v_res_2824_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_opts_2822_, v_opt_2823_);
lean_dec_ref(v_opt_2823_);
lean_dec_ref(v_opts_2822_);
v_r_2825_ = lean_box(v_res_2824_);
return v_r_2825_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg(lean_object* v_x_2826_){
_start:
{
if (lean_ptr_tag(v_x_2826_) == 0)
{
lean_object* v_a_2828_; uint8_t v_tag_2829_; 
v_a_2828_ = lean_ctor_get(v_x_2826_, 0);
v_tag_2829_ = 1;
lean_inc(v_a_2828_);
struct lean_results_1 _res = {v_a_2828_, v_tag_2829_};
return _res;
}
else
{
lean_object* v_a_2830_; uint8_t v_tag_2831_; 
v_a_2830_ = lean_ctor_get(v_x_2826_, 0);
v_tag_2831_ = 0;
lean_inc(v_a_2830_);
struct lean_results_1 _res = {v_a_2830_, v_tag_2831_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg___boxed(lean_object* v_x_2832_, lean_object* v___y_2833_){
_start:
{
lean_object* v_res_2834_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg(v_x_2832_);
v_res_2834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2834_, 0, _res.v0);
}
lean_dec_ref(v_x_2832_);
return v_res_2834_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__15(lean_object* v_e_2835_){
_start:
{
if (lean_ptr_tag(v_e_2835_) == 0)
{
uint8_t v___x_2836_; 
v___x_2836_ = 2;
return v___x_2836_;
}
else
{
uint8_t v___x_2837_; 
v___x_2837_ = 0;
return v___x_2837_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__15___boxed(lean_object* v_e_2838_){
_start:
{
uint8_t v_res_2839_; lean_object* v_r_2840_; 
v_res_2839_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__15(v_e_2838_);
lean_dec_ref(v_e_2838_);
v_r_2840_ = lean_box(v_res_2839_);
return v_r_2840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(lean_object* v_opts_2841_, lean_object* v_opt_2842_){
_start:
{
lean_object* v_name_2843_; lean_object* v_defValue_2844_; lean_object* v_map_2845_; lean_object* v___x_2846_; 
v_name_2843_ = lean_ctor_get(v_opt_2842_, 0);
v_defValue_2844_ = lean_ctor_get(v_opt_2842_, 1);
v_map_2845_ = lean_ctor_get(v_opts_2841_, 0);
v___x_2846_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2845_, v_name_2843_);
if (!lean_is_scalar(v___x_2846_))
{
lean_object* v_val_2847_; 
v_val_2847_ = lean_ctor_get(v___x_2846_, 0);
lean_inc(v_val_2847_);
lean_dec_ref_known(v___x_2846_, 1);
if (lean_obj_tag(v_val_2847_) == 3)
{
lean_object* v_v_2848_; 
v_v_2848_ = lean_ctor_get(v_val_2847_, 0);
lean_inc(v_v_2848_);
lean_dec_ref_known(v_val_2847_, 1);
return v_v_2848_;
}
else
{
lean_dec(v_val_2847_);
lean_inc(v_defValue_2844_);
return v_defValue_2844_;
}
}
else
{
lean_inc(v_defValue_2844_);
return v_defValue_2844_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16___boxed(lean_object* v_opts_2849_, lean_object* v_opt_2850_){
_start:
{
lean_object* v_res_2851_; 
v_res_2851_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(v_opts_2849_, v_opt_2850_);
lean_dec_ref(v_opt_2850_);
lean_dec_ref(v_opts_2849_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15(size_t v_sz_2852_, size_t v_i_2853_, lean_object* v_bs_2854_){
_start:
{
uint8_t v___x_2855_; 
v___x_2855_ = lean_usize_dec_lt(v_i_2853_, v_sz_2852_);
if (v___x_2855_ == 0)
{
return v_bs_2854_;
}
else
{
lean_object* v_v_2856_; lean_object* v_msg_2857_; lean_object* v___x_2858_; lean_object* v_bs_x27_2859_; size_t v___x_2860_; size_t v___x_2861_; lean_object* v___x_2862_; 
v_v_2856_ = lean_array_uget_borrowed(v_bs_2854_, v_i_2853_);
v_msg_2857_ = lean_ctor_get(v_v_2856_, 1);
lean_inc_ref(v_msg_2857_);
v___x_2858_ = lean_unsigned_to_nat(0u);
v_bs_x27_2859_ = lean_array_uset(v_bs_2854_, v_i_2853_, v___x_2858_);
v___x_2860_ = ((size_t)1ULL);
v___x_2861_ = lean_usize_add(v_i_2853_, v___x_2860_);
v___x_2862_ = lean_array_uset(v_bs_x27_2859_, v_i_2853_, v_msg_2857_);
v_i_2853_ = v___x_2861_;
v_bs_2854_ = v___x_2862_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15___boxed(lean_object* v_sz_2864_, lean_object* v_i_2865_, lean_object* v_bs_2866_){
_start:
{
size_t v_sz_boxed_2867_; size_t v_i_boxed_2868_; lean_object* v_res_2869_; 
v_sz_boxed_2867_ = lean_unbox_usize(v_sz_2864_);
lean_dec(v_sz_2864_);
v_i_boxed_2868_ = lean_unbox_usize(v_i_2865_);
lean_dec(v_i_2865_);
v_res_2869_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15(v_sz_boxed_2867_, v_i_boxed_2868_, v_bs_2866_);
return v_res_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg(lean_object* v_oldTraces_2870_, lean_object* v_data_2871_, lean_object* v_ref_2872_, lean_object* v_msg_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
lean_object* v_toCold_2879_; lean_object* v_currRecDepth_2880_; lean_object* v_ref_2881_; uint16_t v_optionFlags_2882_; uint8_t v_suppressElabErrors_2883_; uint8_t v_checkDeprecated_2884_; uint8_t v_isRecordingDeps_2885_; lean_object* v_ref_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v_traceState_2889_; lean_object* v_traces_2890_; lean_object* v___x_2891_; size_t v_sz_2892_; size_t v___x_2893_; lean_object* v___x_2894_; lean_object* v_msg_2895_; lean_object* v___y_2896_; uint8_t v___y_2897_; lean_object* v___x_2898_; lean_object* v_traceState_2899_; lean_object* v_env_2900_; lean_object* v_nextMacroScope_2901_; lean_object* v_ngen_2902_; lean_object* v_auxDeclNGen_2903_; lean_object* v_cache_2904_; lean_object* v_recordedDeps_2905_; lean_object* v_messages_2906_; lean_object* v_infoState_2907_; lean_object* v_snapshotTasks_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2929_; 
v_toCold_2879_ = lean_ctor_get(v___y_2876_, 0);
v_currRecDepth_2880_ = lean_ctor_get(v___y_2876_, 1);
v_ref_2881_ = lean_ctor_get(v___y_2876_, 2);
v_optionFlags_2882_ = lean_ctor_get_uint16(v___y_2876_, sizeof(void*)*3);
v_suppressElabErrors_2883_ = lean_ctor_get_uint8(v___y_2876_, sizeof(void*)*3 + 2);
v_checkDeprecated_2884_ = lean_ctor_get_uint8(v___y_2876_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2885_ = lean_ctor_get_uint8(v___y_2876_, sizeof(void*)*3 + 4);
v_ref_2886_ = l_Lean_replaceRef(v_ref_2872_, v_ref_2881_);
lean_inc(v_currRecDepth_2880_);
lean_inc_ref(v_toCold_2879_);
v___x_2887_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2887_, 0, v_toCold_2879_);
lean_ctor_set(v___x_2887_, 1, v_currRecDepth_2880_);
lean_ctor_set(v___x_2887_, 2, v_ref_2886_);
lean_ctor_set_uint16(v___x_2887_, sizeof(void*)*3, v_optionFlags_2882_);
lean_ctor_set_uint8(v___x_2887_, sizeof(void*)*3 + 2, v_suppressElabErrors_2883_);
lean_ctor_set_uint8(v___x_2887_, sizeof(void*)*3 + 3, v_checkDeprecated_2884_);
lean_ctor_set_uint8(v___x_2887_, sizeof(void*)*3 + 4, v_isRecordingDeps_2885_);
v___x_2888_ = lean_st_ref_get(v___y_2877_);
v_traceState_2889_ = lean_ctor_get(v___x_2888_, 4);
lean_inc_ref(v_traceState_2889_);
lean_dec(v___x_2888_);
v_traces_2890_ = lean_ctor_get(v_traceState_2889_, 0);
lean_inc_ref(v_traces_2890_);
lean_dec_ref(v_traceState_2889_);
v___x_2891_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2890_);
lean_dec_ref(v_traces_2890_);
v_sz_2892_ = lean_array_size(v___x_2891_);
v___x_2893_ = ((size_t)0ULL);
v___x_2894_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15(v_sz_2892_, v___x_2893_, v___x_2891_);
v_msg_2895_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2895_, 0, v_data_2871_);
lean_ctor_set(v_msg_2895_, 1, v_msg_2873_);
lean_ctor_set(v_msg_2895_, 2, v___x_2894_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_2895_, v___y_2874_, v___y_2875_, v___x_2887_, v___y_2877_);
v___y_2896_ = _res.v0;
v___y_2897_ = _res.v1;
}
lean_dec_ref_known(v___x_2887_, 3);
v___x_2898_ = lean_st_ref_take(v___y_2877_);
v_traceState_2899_ = lean_ctor_get(v___x_2898_, 4);
v_env_2900_ = lean_ctor_get(v___x_2898_, 0);
v_nextMacroScope_2901_ = lean_ctor_get(v___x_2898_, 1);
v_ngen_2902_ = lean_ctor_get(v___x_2898_, 2);
v_auxDeclNGen_2903_ = lean_ctor_get(v___x_2898_, 3);
v_cache_2904_ = lean_ctor_get(v___x_2898_, 5);
v_recordedDeps_2905_ = lean_ctor_get(v___x_2898_, 6);
v_messages_2906_ = lean_ctor_get(v___x_2898_, 7);
v_infoState_2907_ = lean_ctor_get(v___x_2898_, 8);
v_snapshotTasks_2908_ = lean_ctor_get(v___x_2898_, 9);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___x_2898_);
if (v_isSharedCheck_2929_ == 0)
{
v___x_2910_ = v___x_2898_;
v_isShared_2911_ = v_isSharedCheck_2929_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_snapshotTasks_2908_);
lean_inc(v_infoState_2907_);
lean_inc(v_messages_2906_);
lean_inc(v_recordedDeps_2905_);
lean_inc(v_cache_2904_);
lean_inc(v_traceState_2899_);
lean_inc(v_auxDeclNGen_2903_);
lean_inc(v_ngen_2902_);
lean_inc(v_nextMacroScope_2901_);
lean_inc(v_env_2900_);
lean_dec(v___x_2898_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2929_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
uint64_t v_tid_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2927_; 
v_tid_2912_ = lean_ctor_get_uint64(v_traceState_2899_, sizeof(void*)*1);
v_isSharedCheck_2927_ = !lean_is_exclusive(v_traceState_2899_);
if (v_isSharedCheck_2927_ == 0)
{
lean_object* v_unused_2928_; 
v_unused_2928_ = lean_ctor_get(v_traceState_2899_, 0);
lean_dec(v_unused_2928_);
v___x_2914_ = v_traceState_2899_;
v_isShared_2915_ = v_isSharedCheck_2927_;
goto v_resetjp_2913_;
}
else
{
lean_dec(v_traceState_2899_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2927_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2920_; 
v___x_2916_ = lean_box(0);
v___x_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2917_, 0, v_ref_2872_);
lean_ctor_set(v___x_2917_, 1, v___y_2896_);
v___x_2918_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2870_, v___x_2917_);
if (v_isShared_2915_ == 0)
{
lean_ctor_set(v___x_2914_, 0, v___x_2918_);
v___x_2920_ = v___x_2914_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v___x_2918_);
lean_ctor_set_uint64(v_reuseFailAlloc_2926_, sizeof(void*)*1, v_tid_2912_);
v___x_2920_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
lean_object* v___x_2922_; 
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 4, v___x_2920_);
v___x_2922_ = v___x_2910_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2925_; 
v_reuseFailAlloc_2925_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2925_, 0, v_env_2900_);
lean_ctor_set(v_reuseFailAlloc_2925_, 1, v_nextMacroScope_2901_);
lean_ctor_set(v_reuseFailAlloc_2925_, 2, v_ngen_2902_);
lean_ctor_set(v_reuseFailAlloc_2925_, 3, v_auxDeclNGen_2903_);
lean_ctor_set(v_reuseFailAlloc_2925_, 4, v___x_2920_);
lean_ctor_set(v_reuseFailAlloc_2925_, 5, v_cache_2904_);
lean_ctor_set(v_reuseFailAlloc_2925_, 6, v_recordedDeps_2905_);
lean_ctor_set(v_reuseFailAlloc_2925_, 7, v_messages_2906_);
lean_ctor_set(v_reuseFailAlloc_2925_, 8, v_infoState_2907_);
lean_ctor_set(v_reuseFailAlloc_2925_, 9, v_snapshotTasks_2908_);
v___x_2922_ = v_reuseFailAlloc_2925_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
lean_object* v___x_2923_; uint8_t v_tag_2924_; 
v___x_2923_ = lean_st_ref_put(v___y_2877_, v___x_2922_);
v_tag_2924_ = 0;
struct lean_results_1 _res = {v___x_2916_, v_tag_2924_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg___boxed(lean_object* v_oldTraces_2930_, lean_object* v_data_2931_, lean_object* v_ref_2932_, lean_object* v_msg_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_){
_start:
{
lean_object* v_res_2939_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg(v_oldTraces_2930_, v_data_2931_, v_ref_2932_, v_msg_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v_res_2939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2939_, 0, _res.v0);
}
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
return v_res_2939_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1(void){
_start:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2941_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__0));
v___x_2942_ = l_Lean_stringToMessageData(v___x_2941_);
return v___x_2942_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6(lean_object* v_cls_2943_, uint8_t v_collapsed_2944_, lean_object* v_tag_2945_, lean_object* v_opts_2946_, uint8_t v_clsEnabled_2947_, lean_object* v_oldTraces_2948_, lean_object* v_msg_2949_, lean_object* v_resStartStop_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_){
_start:
{
lean_object* v_fst_2958_; lean_object* v_snd_2959_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v_data_2963_; lean_object* v_fst_2969_; lean_object* v_snd_2970_; lean_object* v___x_2971_; uint8_t v___x_2972_; lean_object* v___y_2974_; lean_object* v_a_2975_; uint8_t v___y_2990_; double v___y_3023_; 
v_fst_2958_ = lean_ctor_get(v_resStartStop_2950_, 0);
lean_inc(v_fst_2958_);
v_snd_2959_ = lean_ctor_get(v_resStartStop_2950_, 1);
lean_inc(v_snd_2959_);
lean_dec_ref(v_resStartStop_2950_);
v_fst_2969_ = lean_ctor_get(v_snd_2959_, 0);
lean_inc(v_fst_2969_);
v_snd_2970_ = lean_ctor_get(v_snd_2959_, 1);
lean_inc(v_snd_2970_);
lean_dec(v_snd_2959_);
v___x_2971_ = l_Lean_trace_profiler;
v___x_2972_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_opts_2946_, v___x_2971_);
if (v___x_2972_ == 0)
{
v___y_2990_ = v___x_2972_;
goto v___jp_2989_;
}
else
{
lean_object* v___x_3028_; uint8_t v___x_3029_; 
v___x_3028_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3029_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_opts_2946_, v___x_3028_);
if (v___x_3029_ == 0)
{
lean_object* v___x_3030_; lean_object* v___x_3031_; double v___x_3032_; double v___x_3033_; double v___x_3034_; 
v___x_3030_ = l_Lean_trace_profiler_threshold;
v___x_3031_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(v_opts_2946_, v___x_3030_);
v___x_3032_ = lean_float_of_nat(v___x_3031_);
lean_dec(v___x_3031_);
v___x_3033_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3034_ = lean_float_div(v___x_3032_, v___x_3033_);
v___y_3023_ = v___x_3034_;
goto v___jp_3022_;
}
else
{
lean_object* v___x_3035_; lean_object* v___x_3036_; double v___x_3037_; 
v___x_3035_ = l_Lean_trace_profiler_threshold;
v___x_3036_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(v_opts_2946_, v___x_3035_);
v___x_3037_ = lean_float_of_nat(v___x_3036_);
lean_dec(v___x_3036_);
v___y_3023_ = v___x_3037_;
goto v___jp_3022_;
}
}
v___jp_2960_:
{
lean_object* v___y_2964_; uint8_t v___y_2965_; 
lean_inc(v___y_2961_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg(v_oldTraces_2948_, v_data_2963_, v___y_2961_, v___y_2962_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_);
v___y_2964_ = _res.v0;
v___y_2965_ = _res.v1;
}
if (v___y_2965_ == 0)
{
lean_object* v___y_2966_; uint8_t v___y_2967_; 
lean_dec(v___y_2964_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg(v_fst_2958_);
v___y_2966_ = _res.v0;
v___y_2967_ = _res.v1;
}
lean_dec(v_fst_2958_);
struct lean_results_1 _res = {v___y_2966_, v___y_2967_};
return _res;
}
else
{
uint8_t v_tag_2968_; 
lean_dec(v_fst_2958_);
v_tag_2968_ = 1;
struct lean_results_1 _res = {v___y_2964_, v_tag_2968_};
return _res;
}
}
v___jp_2973_:
{
uint8_t v_result_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; double v___x_2979_; lean_object* v_data_2980_; 
v_result_2976_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__15(v_fst_2958_);
v___x_2977_ = lean_box(v_result_2976_);
v___x_2978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2978_, 0, v___x_2977_);
v___x_2979_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2945_);
lean_inc_ref(v___x_2978_);
lean_inc(v_cls_2943_);
v_data_2980_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2980_, 0, v_cls_2943_);
lean_ctor_set(v_data_2980_, 1, v___x_2978_);
lean_ctor_set(v_data_2980_, 2, v_tag_2945_);
lean_ctor_set_float(v_data_2980_, sizeof(void*)*3, v___x_2979_);
lean_ctor_set_float(v_data_2980_, sizeof(void*)*3 + 8, v___x_2979_);
lean_ctor_set_uint8(v_data_2980_, sizeof(void*)*3 + 16, v_collapsed_2944_);
if (v___x_2972_ == 0)
{
lean_dec_ref_known(v___x_2978_, 1);
lean_dec(v_snd_2970_);
lean_dec(v_fst_2969_);
lean_dec_ref(v_tag_2945_);
lean_dec(v_cls_2943_);
v___y_2961_ = v___y_2974_;
v___y_2962_ = v_a_2975_;
v_data_2963_ = v_data_2980_;
goto v___jp_2960_;
}
else
{
lean_object* v_data_2981_; double v___x_2982_; double v___x_2983_; 
lean_dec_ref_known(v_data_2980_, 3);
v_data_2981_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2981_, 0, v_cls_2943_);
lean_ctor_set(v_data_2981_, 1, v___x_2978_);
lean_ctor_set(v_data_2981_, 2, v_tag_2945_);
v___x_2982_ = lean_unbox_float(v_fst_2969_);
lean_dec(v_fst_2969_);
lean_ctor_set_float(v_data_2981_, sizeof(void*)*3, v___x_2982_);
v___x_2983_ = lean_unbox_float(v_snd_2970_);
lean_dec(v_snd_2970_);
lean_ctor_set_float(v_data_2981_, sizeof(void*)*3 + 8, v___x_2983_);
lean_ctor_set_uint8(v_data_2981_, sizeof(void*)*3 + 16, v_collapsed_2944_);
v___y_2961_ = v___y_2974_;
v___y_2962_ = v_a_2975_;
v_data_2963_ = v_data_2981_;
goto v___jp_2960_;
}
}
v___jp_2984_:
{
lean_object* v_ref_2985_; lean_object* v___x_2986_; 
v_ref_2985_ = lean_ctor_get(v___y_2955_, 2);
lean_inc(v___y_2956_);
lean_inc_ref(v___y_2955_);
lean_inc(v___y_2954_);
lean_inc_ref(v___y_2953_);
lean_inc(v___y_2952_);
lean_inc(v___y_2951_);
lean_inc(v_fst_2958_);
v___x_2986_ = lean_apply_8(v_msg_2949_, v_fst_2958_, v___y_2951_, v___y_2952_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_, lean_box(0));
if (lean_ptr_tag(v___x_2986_) == 0)
{
lean_object* v_a_2987_; 
v_a_2987_ = lean_ctor_get(v___x_2986_, 0);
lean_inc(v_a_2987_);
lean_dec_ref_known(v___x_2986_, 1);
v___y_2974_ = v_ref_2985_;
v_a_2975_ = v_a_2987_;
goto v___jp_2973_;
}
else
{
lean_object* v___x_2988_; 
lean_dec_ref_known(v___x_2986_, 1);
v___x_2988_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1);
v___y_2974_ = v_ref_2985_;
v_a_2975_ = v___x_2988_;
goto v___jp_2973_;
}
}
v___jp_2989_:
{
if (v_clsEnabled_2947_ == 0)
{
if (v___y_2990_ == 0)
{
lean_object* v___x_2991_; lean_object* v_traceState_2992_; lean_object* v_env_2993_; lean_object* v_nextMacroScope_2994_; lean_object* v_ngen_2995_; lean_object* v_auxDeclNGen_2996_; lean_object* v_cache_2997_; lean_object* v_recordedDeps_2998_; lean_object* v_messages_2999_; lean_object* v_infoState_3000_; lean_object* v_snapshotTasks_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3021_; 
lean_dec(v_snd_2970_);
lean_dec(v_fst_2969_);
lean_dec_ref(v_msg_2949_);
lean_dec_ref(v_tag_2945_);
lean_dec(v_cls_2943_);
v___x_2991_ = lean_st_ref_take(v___y_2956_);
v_traceState_2992_ = lean_ctor_get(v___x_2991_, 4);
v_env_2993_ = lean_ctor_get(v___x_2991_, 0);
v_nextMacroScope_2994_ = lean_ctor_get(v___x_2991_, 1);
v_ngen_2995_ = lean_ctor_get(v___x_2991_, 2);
v_auxDeclNGen_2996_ = lean_ctor_get(v___x_2991_, 3);
v_cache_2997_ = lean_ctor_get(v___x_2991_, 5);
v_recordedDeps_2998_ = lean_ctor_get(v___x_2991_, 6);
v_messages_2999_ = lean_ctor_get(v___x_2991_, 7);
v_infoState_3000_ = lean_ctor_get(v___x_2991_, 8);
v_snapshotTasks_3001_ = lean_ctor_get(v___x_2991_, 9);
v_isSharedCheck_3021_ = !lean_is_exclusive(v___x_2991_);
if (v_isSharedCheck_3021_ == 0)
{
v___x_3003_ = v___x_2991_;
v_isShared_3004_ = v_isSharedCheck_3021_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_snapshotTasks_3001_);
lean_inc(v_infoState_3000_);
lean_inc(v_messages_2999_);
lean_inc(v_recordedDeps_2998_);
lean_inc(v_cache_2997_);
lean_inc(v_traceState_2992_);
lean_inc(v_auxDeclNGen_2996_);
lean_inc(v_ngen_2995_);
lean_inc(v_nextMacroScope_2994_);
lean_inc(v_env_2993_);
lean_dec(v___x_2991_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3021_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
uint64_t v_tid_3005_; lean_object* v_traces_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3020_; 
v_tid_3005_ = lean_ctor_get_uint64(v_traceState_2992_, sizeof(void*)*1);
v_traces_3006_ = lean_ctor_get(v_traceState_2992_, 0);
v_isSharedCheck_3020_ = !lean_is_exclusive(v_traceState_2992_);
if (v_isSharedCheck_3020_ == 0)
{
v___x_3008_ = v_traceState_2992_;
v_isShared_3009_ = v_isSharedCheck_3020_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_traces_3006_);
lean_dec(v_traceState_2992_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3020_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v___x_3010_; lean_object* v___x_3012_; 
v___x_3010_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2948_, v_traces_3006_);
lean_dec_ref(v_traces_3006_);
if (v_isShared_3009_ == 0)
{
lean_ctor_set(v___x_3008_, 0, v___x_3010_);
v___x_3012_ = v___x_3008_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v___x_3010_);
lean_ctor_set_uint64(v_reuseFailAlloc_3019_, sizeof(void*)*1, v_tid_3005_);
v___x_3012_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
lean_object* v___x_3014_; 
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 4, v___x_3012_);
v___x_3014_ = v___x_3003_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_env_2993_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v_nextMacroScope_2994_);
lean_ctor_set(v_reuseFailAlloc_3018_, 2, v_ngen_2995_);
lean_ctor_set(v_reuseFailAlloc_3018_, 3, v_auxDeclNGen_2996_);
lean_ctor_set(v_reuseFailAlloc_3018_, 4, v___x_3012_);
lean_ctor_set(v_reuseFailAlloc_3018_, 5, v_cache_2997_);
lean_ctor_set(v_reuseFailAlloc_3018_, 6, v_recordedDeps_2998_);
lean_ctor_set(v_reuseFailAlloc_3018_, 7, v_messages_2999_);
lean_ctor_set(v_reuseFailAlloc_3018_, 8, v_infoState_3000_);
lean_ctor_set(v_reuseFailAlloc_3018_, 9, v_snapshotTasks_3001_);
v___x_3014_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
lean_object* v___x_3015_; lean_object* v___y_3016_; uint8_t v___y_3017_; 
v___x_3015_ = lean_st_ref_put(v___y_2956_, v___x_3014_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg(v_fst_2958_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
lean_dec(v_fst_2958_);
struct lean_results_1 _res = {v___y_3016_, v___y_3017_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2984_;
}
}
else
{
goto v___jp_2984_;
}
}
v___jp_3022_:
{
double v___x_3024_; double v___x_3025_; double v___x_3026_; uint8_t v___x_3027_; 
v___x_3024_ = lean_unbox_float(v_snd_2970_);
v___x_3025_ = lean_unbox_float(v_fst_2969_);
v___x_3026_ = lean_float_sub(v___x_3024_, v___x_3025_);
v___x_3027_ = lean_float_decLt(v___y_3023_, v___x_3026_);
v___y_2990_ = v___x_3027_;
goto v___jp_2989_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___boxed(lean_object* v_cls_3038_, lean_object* v_collapsed_3039_, lean_object* v_tag_3040_, lean_object* v_opts_3041_, lean_object* v_clsEnabled_3042_, lean_object* v_oldTraces_3043_, lean_object* v_msg_3044_, lean_object* v_resStartStop_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_){
_start:
{
uint8_t v_collapsed_boxed_3053_; uint8_t v_clsEnabled_boxed_3054_; lean_object* v_res_3055_; 
v_collapsed_boxed_3053_ = lean_unbox(v_collapsed_3039_);
v_clsEnabled_boxed_3054_ = lean_unbox(v_clsEnabled_3042_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6(v_cls_3038_, v_collapsed_boxed_3053_, v_tag_3040_, v_opts_3041_, v_clsEnabled_boxed_3054_, v_oldTraces_3043_, v_msg_3044_, v_resStartStop_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_);
v_res_3055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3055_, 0, _res.v0);
}
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec_ref(v___y_3048_);
lean_dec(v___y_3047_);
lean_dec(v___y_3046_);
lean_dec_ref(v_opts_3041_);
return v_res_3055_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3056_ = lean_unsigned_to_nat(32u);
v___x_3057_ = lean_mk_empty_array_with_capacity(v___x_3056_);
v___x_3058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3057_);
return v___x_3058_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1(void){
_start:
{
size_t v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3059_ = ((size_t)5ULL);
v___x_3060_ = lean_unsigned_to_nat(0u);
v___x_3061_ = lean_unsigned_to_nat(32u);
v___x_3062_ = lean_mk_empty_array_with_capacity(v___x_3061_);
v___x_3063_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__0);
v___x_3064_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3064_, 0, v___x_3063_);
lean_ctor_set(v___x_3064_, 1, v___x_3062_);
lean_ctor_set(v___x_3064_, 2, v___x_3060_);
lean_ctor_set(v___x_3064_, 3, v___x_3060_);
lean_ctor_set_usize(v___x_3064_, 4, v___x_3059_);
return v___x_3064_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg(lean_object* v___y_3065_){
_start:
{
lean_object* v___x_3067_; lean_object* v_traceState_3068_; lean_object* v_traces_3069_; lean_object* v___x_3070_; lean_object* v_traceState_3071_; lean_object* v_env_3072_; lean_object* v_nextMacroScope_3073_; lean_object* v_ngen_3074_; lean_object* v_auxDeclNGen_3075_; lean_object* v_cache_3076_; lean_object* v_recordedDeps_3077_; lean_object* v_messages_3078_; lean_object* v_infoState_3079_; lean_object* v_snapshotTasks_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3099_; 
v___x_3067_ = lean_st_ref_get(v___y_3065_);
v_traceState_3068_ = lean_ctor_get(v___x_3067_, 4);
lean_inc_ref(v_traceState_3068_);
lean_dec(v___x_3067_);
v_traces_3069_ = lean_ctor_get(v_traceState_3068_, 0);
lean_inc_ref(v_traces_3069_);
lean_dec_ref(v_traceState_3068_);
v___x_3070_ = lean_st_ref_take(v___y_3065_);
v_traceState_3071_ = lean_ctor_get(v___x_3070_, 4);
v_env_3072_ = lean_ctor_get(v___x_3070_, 0);
v_nextMacroScope_3073_ = lean_ctor_get(v___x_3070_, 1);
v_ngen_3074_ = lean_ctor_get(v___x_3070_, 2);
v_auxDeclNGen_3075_ = lean_ctor_get(v___x_3070_, 3);
v_cache_3076_ = lean_ctor_get(v___x_3070_, 5);
v_recordedDeps_3077_ = lean_ctor_get(v___x_3070_, 6);
v_messages_3078_ = lean_ctor_get(v___x_3070_, 7);
v_infoState_3079_ = lean_ctor_get(v___x_3070_, 8);
v_snapshotTasks_3080_ = lean_ctor_get(v___x_3070_, 9);
v_isSharedCheck_3099_ = !lean_is_exclusive(v___x_3070_);
if (v_isSharedCheck_3099_ == 0)
{
v___x_3082_ = v___x_3070_;
v_isShared_3083_ = v_isSharedCheck_3099_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_snapshotTasks_3080_);
lean_inc(v_infoState_3079_);
lean_inc(v_messages_3078_);
lean_inc(v_recordedDeps_3077_);
lean_inc(v_cache_3076_);
lean_inc(v_traceState_3071_);
lean_inc(v_auxDeclNGen_3075_);
lean_inc(v_ngen_3074_);
lean_inc(v_nextMacroScope_3073_);
lean_inc(v_env_3072_);
lean_dec(v___x_3070_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3099_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
uint64_t v_tid_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3097_; 
v_tid_3084_ = lean_ctor_get_uint64(v_traceState_3071_, sizeof(void*)*1);
v_isSharedCheck_3097_ = !lean_is_exclusive(v_traceState_3071_);
if (v_isSharedCheck_3097_ == 0)
{
lean_object* v_unused_3098_; 
v_unused_3098_ = lean_ctor_get(v_traceState_3071_, 0);
lean_dec(v_unused_3098_);
v___x_3086_ = v_traceState_3071_;
v_isShared_3087_ = v_isSharedCheck_3097_;
goto v_resetjp_3085_;
}
else
{
lean_dec(v_traceState_3071_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3097_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3088_; lean_object* v___x_3090_; 
v___x_3088_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1);
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 0, v___x_3088_);
v___x_3090_ = v___x_3086_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v___x_3088_);
lean_ctor_set_uint64(v_reuseFailAlloc_3096_, sizeof(void*)*1, v_tid_3084_);
v___x_3090_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
lean_object* v___x_3092_; 
if (v_isShared_3083_ == 0)
{
lean_ctor_set(v___x_3082_, 4, v___x_3090_);
v___x_3092_ = v___x_3082_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_env_3072_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v_nextMacroScope_3073_);
lean_ctor_set(v_reuseFailAlloc_3095_, 2, v_ngen_3074_);
lean_ctor_set(v_reuseFailAlloc_3095_, 3, v_auxDeclNGen_3075_);
lean_ctor_set(v_reuseFailAlloc_3095_, 4, v___x_3090_);
lean_ctor_set(v_reuseFailAlloc_3095_, 5, v_cache_3076_);
lean_ctor_set(v_reuseFailAlloc_3095_, 6, v_recordedDeps_3077_);
lean_ctor_set(v_reuseFailAlloc_3095_, 7, v_messages_3078_);
lean_ctor_set(v_reuseFailAlloc_3095_, 8, v_infoState_3079_);
lean_ctor_set(v_reuseFailAlloc_3095_, 9, v_snapshotTasks_3080_);
v___x_3092_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
lean_object* v___x_3093_; uint8_t v_tag_3094_; 
v___x_3093_ = lean_st_ref_put(v___y_3065_, v___x_3092_);
v_tag_3094_ = 0;
struct lean_results_1 _res = {v_traces_3069_, v_tag_3094_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___boxed(lean_object* v___y_3100_, lean_object* v___y_3101_){
_start:
{
lean_object* v_res_3102_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg(v___y_3100_);
v_res_3102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3102_, 0, _res.v0);
}
lean_dec(v___y_3100_);
return v_res_3102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___lam__0(lean_object* v_x_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_){
_start:
{
lean_object* v___x_3111_; 
lean_inc(v___y_3105_);
lean_inc(v___y_3104_);
v___x_3111_ = lean_apply_7(v_x_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3111_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3111_);
lean_dec_ref(v___x_3111_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___lam__0___boxed(lean_object* v_x_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v_res_3120_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___lam__0(v_x_3112_, v___y_3113_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
v_res_3120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3120_, 0, _res.v0);
}
lean_dec(v___y_3114_);
lean_dec(v___y_3113_);
return v_res_3120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(lean_object* v_lctx_3121_, lean_object* v_localInsts_3122_, lean_object* v_x_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_){
_start:
{
lean_object* v___f_3131_; lean_object* v___y_3132_; uint8_t v___y_3133_; 
lean_inc(v___y_3125_);
lean_inc(v___y_3124_);
v___f_3131_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3131_, 0, v_x_3123_);
lean_closure_set(v___f_3131_, 1, v___y_3124_);
lean_closure_set(v___f_3131_, 2, v___y_3125_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_3121_, v_localInsts_3122_, v___f_3131_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_);
v___y_3132_ = _res.v0;
v___y_3133_ = _res.v1;
}
if (v___y_3133_ == 0)
{
struct lean_results_1 _res = {v___y_3132_, v___y_3133_};
return _res;
}
else
{
uint8_t v_tag_3134_; 
v_tag_3134_ = 1;
struct lean_results_1 _res = {v___y_3132_, v_tag_3134_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg___boxed(lean_object* v_lctx_3135_, lean_object* v_localInsts_3136_, lean_object* v_x_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_){
_start:
{
lean_object* v_res_3145_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(v_lctx_3135_, v_localInsts_3136_, v_x_3137_, v___y_3138_, v___y_3139_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_);
v_res_3145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3145_, 0, _res.v0);
}
lean_dec(v___y_3143_);
lean_dec_ref(v___y_3142_);
lean_dec(v___y_3141_);
lean_dec_ref(v___y_3140_);
lean_dec(v___y_3139_);
lean_dec(v___y_3138_);
return v_res_3145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg(lean_object* v___y_3146_){
_start:
{
lean_object* v___x_3148_; lean_object* v_ngen_3149_; lean_object* v_namePrefix_3150_; lean_object* v_idx_3151_; lean_object* v___x_3153_; uint8_t v_isShared_3154_; uint8_t v_isSharedCheck_3181_; 
v___x_3148_ = lean_st_ref_get(v___y_3146_);
v_ngen_3149_ = lean_ctor_get(v___x_3148_, 2);
lean_inc_ref(v_ngen_3149_);
lean_dec(v___x_3148_);
v_namePrefix_3150_ = lean_ctor_get(v_ngen_3149_, 0);
v_idx_3151_ = lean_ctor_get(v_ngen_3149_, 1);
v_isSharedCheck_3181_ = !lean_is_exclusive(v_ngen_3149_);
if (v_isSharedCheck_3181_ == 0)
{
v___x_3153_ = v_ngen_3149_;
v_isShared_3154_ = v_isSharedCheck_3181_;
goto v_resetjp_3152_;
}
else
{
lean_inc(v_idx_3151_);
lean_inc(v_namePrefix_3150_);
lean_dec(v_ngen_3149_);
v___x_3153_ = lean_box(0);
v_isShared_3154_ = v_isSharedCheck_3181_;
goto v_resetjp_3152_;
}
v_resetjp_3152_:
{
lean_object* v_r_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3159_; 
lean_inc(v_idx_3151_);
lean_inc(v_namePrefix_3150_);
v_r_3155_ = l_Lean_Name_num___override(v_namePrefix_3150_, v_idx_3151_);
v___x_3156_ = lean_unsigned_to_nat(1u);
v___x_3157_ = lean_nat_add(v_idx_3151_, v___x_3156_);
lean_dec(v_idx_3151_);
if (v_isShared_3154_ == 0)
{
lean_ctor_set(v___x_3153_, 1, v___x_3157_);
v___x_3159_ = v___x_3153_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v_namePrefix_3150_);
lean_ctor_set(v_reuseFailAlloc_3180_, 1, v___x_3157_);
v___x_3159_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3158_;
}
v_reusejp_3158_:
{
lean_object* v___x_3160_; lean_object* v_env_3161_; lean_object* v_nextMacroScope_3162_; lean_object* v_auxDeclNGen_3163_; lean_object* v_traceState_3164_; lean_object* v_cache_3165_; lean_object* v_recordedDeps_3166_; lean_object* v_messages_3167_; lean_object* v_infoState_3168_; lean_object* v_snapshotTasks_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3178_; 
v___x_3160_ = lean_st_ref_take(v___y_3146_);
v_env_3161_ = lean_ctor_get(v___x_3160_, 0);
v_nextMacroScope_3162_ = lean_ctor_get(v___x_3160_, 1);
v_auxDeclNGen_3163_ = lean_ctor_get(v___x_3160_, 3);
v_traceState_3164_ = lean_ctor_get(v___x_3160_, 4);
v_cache_3165_ = lean_ctor_get(v___x_3160_, 5);
v_recordedDeps_3166_ = lean_ctor_get(v___x_3160_, 6);
v_messages_3167_ = lean_ctor_get(v___x_3160_, 7);
v_infoState_3168_ = lean_ctor_get(v___x_3160_, 8);
v_snapshotTasks_3169_ = lean_ctor_get(v___x_3160_, 9);
v_isSharedCheck_3178_ = !lean_is_exclusive(v___x_3160_);
if (v_isSharedCheck_3178_ == 0)
{
lean_object* v_unused_3179_; 
v_unused_3179_ = lean_ctor_get(v___x_3160_, 2);
lean_dec(v_unused_3179_);
v___x_3171_ = v___x_3160_;
v_isShared_3172_ = v_isSharedCheck_3178_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_snapshotTasks_3169_);
lean_inc(v_infoState_3168_);
lean_inc(v_messages_3167_);
lean_inc(v_recordedDeps_3166_);
lean_inc(v_cache_3165_);
lean_inc(v_traceState_3164_);
lean_inc(v_auxDeclNGen_3163_);
lean_inc(v_nextMacroScope_3162_);
lean_inc(v_env_3161_);
lean_dec(v___x_3160_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3178_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v___x_3174_; 
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 2, v___x_3159_);
v___x_3174_ = v___x_3171_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v_env_3161_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v_nextMacroScope_3162_);
lean_ctor_set(v_reuseFailAlloc_3177_, 2, v___x_3159_);
lean_ctor_set(v_reuseFailAlloc_3177_, 3, v_auxDeclNGen_3163_);
lean_ctor_set(v_reuseFailAlloc_3177_, 4, v_traceState_3164_);
lean_ctor_set(v_reuseFailAlloc_3177_, 5, v_cache_3165_);
lean_ctor_set(v_reuseFailAlloc_3177_, 6, v_recordedDeps_3166_);
lean_ctor_set(v_reuseFailAlloc_3177_, 7, v_messages_3167_);
lean_ctor_set(v_reuseFailAlloc_3177_, 8, v_infoState_3168_);
lean_ctor_set(v_reuseFailAlloc_3177_, 9, v_snapshotTasks_3169_);
v___x_3174_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
lean_object* v___x_3175_; uint8_t v_tag_3176_; 
v___x_3175_ = lean_st_ref_put(v___y_3146_, v___x_3174_);
v_tag_3176_ = 0;
struct lean_results_1 _res = {v_r_3155_, v_tag_3176_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg___boxed(lean_object* v___y_3182_, lean_object* v___y_3183_){
_start:
{
lean_object* v_res_3184_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg(v___y_3182_);
v_res_3184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3184_, 0, _res.v0);
}
lean_dec(v___y_3182_);
return v_res_3184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1(lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_){
_start:
{
lean_object* v___y_3192_; uint8_t v___y_3193_; uint8_t v_tag_3194_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg(v___y_3190_);
v___y_3192_ = _res.v0;
v___y_3193_ = _res.v1;
}
v_tag_3194_ = 0;
struct lean_results_1 _res = {v___y_3192_, v_tag_3194_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1___boxed(lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_){
_start:
{
lean_object* v_res_3202_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1(v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
v_res_3202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3202_, 0, _res.v0);
}
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec_ref(v___y_3197_);
lean_dec(v___y_3196_);
lean_dec(v___y_3195_);
return v_res_3202_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; 
v___x_3204_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__0));
v___x_3205_ = l_Lean_stringToMessageData(v___x_3204_);
return v___x_3205_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__3(void){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__2));
v___x_3208_ = l_Lean_stringToMessageData(v___x_3207_);
return v___x_3208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2(lean_object* v_e_3211_, lean_object* v_x_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v___x_3220_; lean_object* v___y_3222_; uint8_t v___x_3231_; 
v___x_3220_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__1, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__1_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__1);
v___x_3231_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v___y_3213_);
if (v___x_3231_ == 0)
{
lean_object* v___x_3232_; 
v___x_3232_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__4));
v___y_3222_ = v___x_3232_;
goto v___jp_3221_;
}
else
{
lean_object* v___x_3233_; 
v___x_3233_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__5));
v___y_3222_ = v___x_3233_;
goto v___jp_3221_;
}
v___jp_3221_:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; uint8_t v_tag_3230_; 
lean_inc_ref(v___y_3222_);
v___x_3223_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3223_, 0, v___y_3222_);
v___x_3224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3224_, 0, v___x_3223_);
v___x_3225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3220_);
lean_ctor_set(v___x_3225_, 1, v___x_3224_);
v___x_3226_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___closed__3);
v___x_3227_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3227_, 0, v___x_3225_);
lean_ctor_set(v___x_3227_, 1, v___x_3226_);
v___x_3228_ = l_Lean_indentExpr(v_e_3211_);
v___x_3229_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3229_, 0, v___x_3227_);
lean_ctor_set(v___x_3229_, 1, v___x_3228_);
v_tag_3230_ = 0;
struct lean_results_1 _res = {v___x_3229_, v_tag_3230_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___boxed(lean_object* v_e_3234_, lean_object* v_x_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_){
_start:
{
lean_object* v_res_3243_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2(v_e_3234_, v_x_3235_, v___y_3236_, v___y_3237_, v___y_3238_, v___y_3239_, v___y_3240_, v___y_3241_);
v_res_3243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3243_, 0, _res.v0);
}
lean_dec(v___y_3241_);
lean_dec_ref(v___y_3240_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3237_);
lean_dec(v___y_3236_);
lean_dec_ref(v_x_3235_);
return v_res_3243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg(lean_object* v_lctx_3244_, lean_object* v_x_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_){
_start:
{
lean_object* v_keyedConfig_3253_; uint8_t v_trackZetaDelta_3254_; lean_object* v_zetaDeltaSet_3255_; lean_object* v_localInstances_3256_; lean_object* v_defEqCtx_x3f_3257_; lean_object* v_synthPendingDepth_3258_; lean_object* v_customCanUnfoldPredicate_x3f_3259_; uint8_t v_univApprox_3260_; uint8_t v_inTypeClassResolution_3261_; uint8_t v_cacheInferType_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
v_keyedConfig_3253_ = lean_ctor_get(v___y_3248_, 0);
v_trackZetaDelta_3254_ = lean_ctor_get_uint8(v___y_3248_, sizeof(void*)*7);
v_zetaDeltaSet_3255_ = lean_ctor_get(v___y_3248_, 1);
v_localInstances_3256_ = lean_ctor_get(v___y_3248_, 3);
v_defEqCtx_x3f_3257_ = lean_ctor_get(v___y_3248_, 4);
v_synthPendingDepth_3258_ = lean_ctor_get(v___y_3248_, 5);
v_customCanUnfoldPredicate_x3f_3259_ = lean_ctor_get(v___y_3248_, 6);
v_univApprox_3260_ = lean_ctor_get_uint8(v___y_3248_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3261_ = lean_ctor_get_uint8(v___y_3248_, sizeof(void*)*7 + 2);
v_cacheInferType_3262_ = lean_ctor_get_uint8(v___y_3248_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_3259_);
lean_inc(v_synthPendingDepth_3258_);
lean_inc(v_defEqCtx_x3f_3257_);
lean_inc_ref(v_localInstances_3256_);
lean_inc(v_zetaDeltaSet_3255_);
lean_inc_ref(v_keyedConfig_3253_);
v___x_3263_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3263_, 0, v_keyedConfig_3253_);
lean_ctor_set(v___x_3263_, 1, v_zetaDeltaSet_3255_);
lean_ctor_set(v___x_3263_, 2, v_lctx_3244_);
lean_ctor_set(v___x_3263_, 3, v_localInstances_3256_);
lean_ctor_set(v___x_3263_, 4, v_defEqCtx_x3f_3257_);
lean_ctor_set(v___x_3263_, 5, v_synthPendingDepth_3258_);
lean_ctor_set(v___x_3263_, 6, v_customCanUnfoldPredicate_x3f_3259_);
lean_ctor_set_uint8(v___x_3263_, sizeof(void*)*7, v_trackZetaDelta_3254_);
lean_ctor_set_uint8(v___x_3263_, sizeof(void*)*7 + 1, v_univApprox_3260_);
lean_ctor_set_uint8(v___x_3263_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3261_);
lean_ctor_set_uint8(v___x_3263_, sizeof(void*)*7 + 3, v_cacheInferType_3262_);
lean_inc(v___y_3251_);
lean_inc_ref(v___y_3250_);
lean_inc(v___y_3249_);
lean_inc(v___y_3247_);
lean_inc(v___y_3246_);
v___x_3264_ = lean_apply_7(v_x_3245_, v___y_3246_, v___y_3247_, v___x_3263_, v___y_3249_, v___y_3250_, v___y_3251_, lean_box(0));
if (lean_ptr_tag(v___x_3264_) == 0)
{
lean_object* v_a_3265_; uint8_t v_tag_3266_; 
v_a_3265_ = lean_ctor_get(v___x_3264_, 0);
lean_inc(v_a_3265_);
lean_dec_ref_known(v___x_3264_, 1);
v_tag_3266_ = 0;
struct lean_results_1 _res = {v_a_3265_, v_tag_3266_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3264_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3264_);
lean_dec_ref(v___x_3264_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg___boxed(lean_object* v_lctx_3267_, lean_object* v_x_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v_res_3276_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg(v_lctx_3267_, v_x_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_);
v_res_3276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3276_, 0, _res.v0);
}
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec(v___y_3272_);
lean_dec_ref(v___y_3271_);
lean_dec(v___y_3270_);
lean_dec(v___y_3269_);
return v_res_3276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(lean_object* v_fvars_3279_, lean_object* v_letFVars_3280_, lean_object* v_lctx_3281_, lean_object* v_v_3282_, lean_object* v_e_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_){
_start:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; 
v___x_3291_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0));
v___x_3292_ = lean_expr_instantiate_rev(v_e_3283_, v_fvars_3279_);
v___x_3293_ = lean_apply_1(v_v_3282_, v___x_3292_);
v___x_3294_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_withLetFVars___boxed), 10, 3);
lean_closure_set(v___x_3294_, 0, lean_box(0));
lean_closure_set(v___x_3294_, 1, v_letFVars_3280_);
lean_closure_set(v___x_3294_, 2, v___x_3293_);
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(v_lctx_3281_, v___x_3291_, v___x_3294_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___boxed(lean_object* v_fvars_3297_, lean_object* v_letFVars_3298_, lean_object* v_lctx_3299_, lean_object* v_v_3300_, lean_object* v_e_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v_res_3309_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(v_fvars_3297_, v_letFVars_3298_, v_lctx_3299_, v_v_3300_, v_e_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
v_res_3309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3309_, 0, _res.v0);
}
lean_dec(v___y_3307_);
lean_dec_ref(v___y_3306_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec(v___y_3303_);
lean_dec(v___y_3302_);
lean_dec_ref(v_e_3301_);
lean_dec_ref(v_fvars_3297_);
return v_res_3309_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3311_; lean_object* v___x_3312_; 
v___x_3311_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__0));
v___x_3312_ = l_Lean_stringToMessageData(v___x_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1(lean_object* v_a_3313_, lean_object* v_a_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
lean_object* v___y_3322_; uint8_t v___y_3323_; 
lean_inc_ref(v_a_3313_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Result_type___redArg(v_a_3313_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v___y_3322_ = _res.v0;
v___y_3323_ = _res.v1;
}
if (v___y_3323_ == 0)
{
lean_object* v_expr_3324_; lean_object* v___x_3326_; uint8_t v_isShared_3327_; uint8_t v_isSharedCheck_3355_; 
v_expr_3324_ = lean_ctor_get(v_a_3314_, 0);
v_isSharedCheck_3355_ = !lean_is_exclusive(v_a_3314_);
if (v_isSharedCheck_3355_ == 0)
{
lean_object* v_unused_3356_; 
v_unused_3356_ = lean_ctor_get(v_a_3314_, 1);
lean_dec(v_unused_3356_);
v___x_3326_ = v_a_3314_;
v_isShared_3327_ = v_isSharedCheck_3355_;
goto v_resetjp_3325_;
}
else
{
lean_inc(v_expr_3324_);
lean_dec(v_a_3314_);
v___x_3326_ = lean_box(0);
v_isShared_3327_ = v_isSharedCheck_3355_;
goto v_resetjp_3325_;
}
v_resetjp_3325_:
{
lean_object* v___y_3328_; uint8_t v___y_3329_; 
lean_inc(v___y_3322_);
lean_inc_ref(v_expr_3324_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expr_3324_, v___y_3322_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v___y_3328_ = _res.v0;
v___y_3329_ = _res.v1;
}
if (v___y_3329_ == 0)
{
uint8_t v___x_3330_; 
v___x_3330_ = lean_unbox(v___y_3328_);
lean_dec(v___y_3328_);
if (v___x_3330_ == 0)
{
lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___y_3333_; uint8_t v___y_3334_; 
v___x_3331_ = lean_box(0);
v___x_3332_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(v___y_3322_, v_expr_3324_, v___x_3331_, v___x_3332_, v___y_3317_);
v___y_3333_ = _res.v0;
v___y_3334_ = _res.v1;
}
if (v___y_3334_ == 0)
{
lean_object* v_expr_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3349_; 
v_expr_3335_ = lean_ctor_get(v_a_3313_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v_a_3313_);
if (v_isSharedCheck_3349_ == 0)
{
lean_object* v_unused_3350_; 
v_unused_3350_ = lean_ctor_get(v_a_3313_, 1);
lean_dec(v_unused_3350_);
v___x_3337_ = v_a_3313_;
v_isShared_3338_ = v_isSharedCheck_3349_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_expr_3335_);
lean_dec(v_a_3313_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3349_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3342_; 
v___x_3339_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__1, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__1_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___closed__1);
v___x_3340_ = l_Lean_indentExpr(v_expr_3335_);
if (v_isShared_3338_ == 0)
{
lean_ctor_set_tag(v___x_3337_, 8);
lean_ctor_set(v___x_3337_, 1, v___x_3340_);
lean_ctor_set(v___x_3337_, 0, v___x_3339_);
v___x_3342_ = v___x_3337_;
goto v_reusejp_3341_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v___x_3339_);
lean_ctor_set(v_reuseFailAlloc_3348_, 1, v___x_3340_);
v___x_3342_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3341_;
}
v_reusejp_3341_:
{
lean_object* v___x_3344_; 
if (v_isShared_3327_ == 0)
{
lean_ctor_set_tag(v___x_3326_, 8);
lean_ctor_set(v___x_3326_, 1, v___y_3333_);
lean_ctor_set(v___x_3326_, 0, v___x_3342_);
v___x_3344_ = v___x_3326_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v___x_3342_);
lean_ctor_set(v_reuseFailAlloc_3347_, 1, v___y_3333_);
v___x_3344_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v___x_3344_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
}
}
}
}
else
{
uint8_t v_tag_3351_; 
lean_del_object(v___x_3326_);
lean_dec_ref(v_a_3313_);
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3333_, v_tag_3351_};
return _res;
}
}
else
{
lean_object* v___x_3352_; uint8_t v_tag_3353_; 
lean_del_object(v___x_3326_);
lean_dec_ref(v_expr_3324_);
lean_dec(v___y_3322_);
lean_dec_ref(v_a_3313_);
v___x_3352_ = lean_box(0);
v_tag_3353_ = 0;
struct lean_results_1 _res = {v___x_3352_, v_tag_3353_};
return _res;
}
}
else
{
uint8_t v_tag_3354_; 
lean_del_object(v___x_3326_);
lean_dec_ref(v_expr_3324_);
lean_dec(v___y_3322_);
lean_dec_ref(v_a_3313_);
v_tag_3354_ = 1;
struct lean_results_1 _res = {v___y_3328_, v_tag_3354_};
return _res;
}
}
}
else
{
uint8_t v_tag_3357_; 
lean_dec_ref(v_a_3314_);
lean_dec_ref(v_a_3313_);
v_tag_3357_ = 1;
struct lean_results_1 _res = {v___y_3322_, v_tag_3357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___boxed(lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
lean_object* v_res_3367_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1(v_a_3358_, v_a_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_);
v_res_3367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3367_, 0, _res.v0);
}
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
lean_dec(v___y_3361_);
lean_dec(v___y_3360_);
return v_res_3367_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3369_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__0));
v___x_3370_ = l_Lean_stringToMessageData(v___x_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27(lean_object* v_e_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_){
_start:
{
if (lean_ptr_tag(v_e_3371_) == 5)
{
lean_object* v_fn_3379_; lean_object* v_arg_3380_; lean_object* v___y_3381_; uint8_t v___y_3382_; 
v_fn_3379_ = lean_ctor_get(v_e_3371_, 0);
v_arg_3380_ = lean_ctor_get(v_e_3371_, 1);
lean_inc_ref(v_fn_3379_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27(v_fn_3379_, v_a_3372_, v_a_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_);
v___y_3381_ = _res.v0;
v___y_3382_ = _res.v1;
}
if (v___y_3382_ == 0)
{
lean_object* v___y_3383_; uint8_t v___y_3384_; 
lean_inc_ref(v_arg_3380_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_arg_3380_, v_a_3372_, v_a_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_);
v___y_3383_ = _res.v0;
v___y_3384_ = _res.v1;
}
if (v___y_3384_ == 0)
{
lean_object* v_expr_3385_; size_t v___x_3386_; size_t v___x_3387_; uint8_t v___x_3388_; 
v_expr_3385_ = lean_ctor_get(v___y_3383_, 0);
lean_inc_ref(v_expr_3385_);
lean_dec(v___y_3383_);
v___x_3386_ = lean_ptr_addr(v_fn_3379_);
v___x_3387_ = lean_ptr_addr(v___y_3381_);
v___x_3388_ = lean_usize_dec_eq(v___x_3386_, v___x_3387_);
if (v___x_3388_ == 0)
{
lean_object* v___x_3389_; uint8_t v_tag_3390_; 
lean_dec_ref_known(v_e_3371_, 2);
v___x_3389_ = l_Lean_Expr_app___override(v___y_3381_, v_expr_3385_);
v_tag_3390_ = 0;
struct lean_results_1 _res = {v___x_3389_, v_tag_3390_};
return _res;
}
else
{
size_t v___x_3391_; size_t v___x_3392_; uint8_t v___x_3393_; 
v___x_3391_ = lean_ptr_addr(v_arg_3380_);
v___x_3392_ = lean_ptr_addr(v_expr_3385_);
v___x_3393_ = lean_usize_dec_eq(v___x_3391_, v___x_3392_);
if (v___x_3393_ == 0)
{
lean_object* v___x_3394_; uint8_t v_tag_3395_; 
lean_dec_ref_known(v_e_3371_, 2);
v___x_3394_ = l_Lean_Expr_app___override(v___y_3381_, v_expr_3385_);
v_tag_3395_ = 0;
struct lean_results_1 _res = {v___x_3394_, v_tag_3395_};
return _res;
}
else
{
uint8_t v_tag_3396_; 
lean_dec_ref(v_expr_3385_);
lean_dec(v___y_3381_);
v_tag_3396_ = 0;
struct lean_results_1 _res = {v_e_3371_, v_tag_3396_};
return _res;
}
}
}
else
{
uint8_t v_tag_3397_; 
lean_dec(v___y_3381_);
lean_dec_ref_known(v_e_3371_, 2);
v_tag_3397_ = 1;
struct lean_results_1 _res = {v___y_3383_, v_tag_3397_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3371_, 2);
struct lean_results_1 _res = {v___y_3381_, v___y_3382_};
return _res;
}
}
else
{
lean_object* v___y_3398_; uint8_t v___y_3399_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_e_3371_, v_a_3372_, v_a_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_);
v___y_3398_ = _res.v0;
v___y_3399_ = _res.v1;
}
if (v___y_3399_ == 0)
{
lean_object* v_expr_3400_; uint8_t v_tag_3401_; 
v_expr_3400_ = lean_ctor_get(v___y_3398_, 0);
lean_inc_ref(v_expr_3400_);
lean_dec(v___y_3398_);
v_tag_3401_ = 0;
struct lean_results_1 _res = {v_expr_3400_, v_tag_3401_};
return _res;
}
else
{
uint8_t v_tag_3402_; 
v_tag_3402_ = 1;
struct lean_results_1 _res = {v___y_3398_, v_tag_3402_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go___boxed(lean_object* v_e_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_, lean_object* v_a_3409_, lean_object* v_a_3410_){
_start:
{
lean_object* v_res_3411_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go(v_e_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_, v_a_3408_, v_a_3409_);
v_res_3411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3411_, 0, _res.v0);
}
lean_dec(v_a_3409_);
lean_dec_ref(v_a_3408_);
lean_dec(v_a_3407_);
lean_dec_ref(v_a_3406_);
lean_dec(v_a_3405_);
lean_dec(v_a_3404_);
return v_res_3411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go(lean_object* v_e_3412_, lean_object* v_a_3413_, lean_object* v_a_3414_, lean_object* v_a_3415_, lean_object* v_a_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_){
_start:
{
if (lean_ptr_tag(v_e_3412_) == 5)
{
lean_object* v_fn_3420_; lean_object* v_arg_3421_; lean_object* v___x_3422_; lean_object* v___y_3423_; uint8_t v___y_3424_; 
v_fn_3420_ = lean_ctor_get(v_e_3412_, 0);
v_arg_3421_ = lean_ctor_get(v_e_3412_, 1);
lean_inc_ref_n(v_fn_3420_, 2);
v___x_3422_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go___boxed), 8, 1);
lean_closure_set(v___x_3422_, 0, v_fn_3420_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(v_fn_3420_, v___x_3422_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_);
v___y_3423_ = _res.v0;
v___y_3424_ = _res.v1;
}
if (v___y_3424_ == 0)
{
lean_object* v___y_3425_; uint8_t v___y_3426_; 
lean_inc_ref(v_arg_3421_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_arg_3421_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_);
v___y_3425_ = _res.v0;
v___y_3426_ = _res.v1;
}
if (v___y_3426_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitApp(v_e_3412_, v___y_3423_, v___y_3425_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_);
}
else
{
lean_dec(v___y_3423_);
lean_dec_ref_known(v_e_3412_, 2);
struct lean_results_1 _res = {v___y_3425_, v___y_3426_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3412_, 2);
struct lean_results_1 _res = {v___y_3423_, v___y_3424_};
return _res;
}
}
else
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_e_3412_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs(lean_object* v_e_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_){
_start:
{
uint8_t v___x_3439_; 
v___x_3439_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_Context_check(v_a_3432_);
if (v___x_3439_ == 0)
{
lean_object* v___y_3440_; uint8_t v___y_3441_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27(v_e_3431_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_);
v___y_3440_ = _res.v0;
v___y_3441_ = _res.v1;
}
if (v___y_3441_ == 0)
{
lean_object* v___x_3442_; lean_object* v___x_3443_; uint8_t v_tag_3444_; 
v___x_3442_ = lean_box(0);
v___x_3443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3443_, 0, v___y_3440_);
lean_ctor_set(v___x_3443_, 1, v___x_3442_);
v_tag_3444_ = 0;
struct lean_results_1 _res = {v___x_3443_, v_tag_3444_};
return _res;
}
else
{
uint8_t v_tag_3445_; 
v_tag_3445_ = 1;
struct lean_results_1 _res = {v___y_3440_, v_tag_3445_};
return _res;
}
}
else
{
lean_object* v___x_3446_; 
v___x_3446_ = l_Lean_Expr_getAppFn(v_e_3431_);
if (lean_ptr_tag(v___x_3446_) == 2)
{
lean_object* v_mvarId_3447_; lean_object* v___y_3449_; uint8_t v___x_3455_; 
v_mvarId_3447_ = lean_ctor_get(v___x_3446_, 0);
lean_inc(v_mvarId_3447_);
lean_dec_ref_known(v___x_3446_, 1);
v___x_3455_ = l_Lean_Expr_isApp(v_e_3431_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; 
v___x_3456_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
v___y_3449_ = v___x_3456_;
goto v___jp_3448_;
}
else
{
lean_object* v___x_3457_; lean_object* v___x_3458_; 
v___x_3457_ = l_Lean_Expr_getAppNumArgs(v_e_3431_);
v___x_3458_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3457_, v_e_3431_);
lean_dec(v___x_3457_);
v___y_3449_ = v___x_3458_;
goto v___jp_3448_;
}
v___jp_3448_:
{
lean_object* v___y_3450_; uint8_t v___y_3451_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkMVar(v_mvarId_3447_, v___y_3449_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_);
v___y_3450_ = _res.v0;
v___y_3451_ = _res.v1;
}
lean_dec(v_mvarId_3447_);
if (v___y_3451_ == 0)
{
lean_dec(v___y_3450_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go(v_e_3431_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_);
}
else
{
uint8_t v_tag_3454_; 
lean_dec_ref(v_e_3431_);
v_tag_3454_ = 1;
struct lean_results_1 _res = {v___y_3450_, v_tag_3454_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_3446_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go(v_e_3431_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs___boxed(lean_object* v_e_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_){
_start:
{
lean_object* v_res_3469_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs(v_e_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_);
v_res_3469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3469_, 0, _res.v0);
}
lean_dec(v_a_3467_);
lean_dec_ref(v_a_3466_);
lean_dec(v_a_3465_);
lean_dec_ref(v_a_3464_);
lean_dec(v_a_3463_);
lean_dec(v_a_3462_);
return v_res_3469_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType(lean_object* v_e_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_){
_start:
{
lean_object* v___y_3478_; uint8_t v___y_3479_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_e_3470_, v_a_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_, v_a_3476_);
v___y_3478_ = _res.v0;
v___y_3479_ = _res.v1;
}
if (v___y_3479_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_ensureType(v___y_3478_, v_a_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_, v_a_3476_);
}
else
{
struct lean_results_1 _res = {v___y_3478_, v___y_3479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType___boxed(lean_object* v_e_3482_, lean_object* v_a_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_){
_start:
{
lean_object* v_res_3490_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType(v_e_3482_, v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_);
v_res_3490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3490_, 0, _res.v0);
}
lean_dec(v_a_3488_);
lean_dec_ref(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec_ref(v_a_3485_);
lean_dec(v_a_3484_);
lean_dec(v_a_3483_);
return v_res_3490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___lam__0(lean_object* v___x_3491_, lean_object* v_fvars_3492_, lean_object* v_doms_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_){
_start:
{
lean_object* v___y_3501_; uint8_t v___y_3502_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v___x_3491_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_);
v___y_3501_ = _res.v0;
v___y_3502_ = _res.v1;
}
if (v___y_3502_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize(v_fvars_3492_, v_doms_3493_, v___y_3501_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_);
}
else
{
struct lean_results_1 _res = {v___y_3501_, v___y_3502_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___lam__0___boxed(lean_object* v___x_3505_, lean_object* v_fvars_3506_, lean_object* v_doms_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_){
_start:
{
lean_object* v_res_3515_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___lam__0(v___x_3505_, v_fvars_3506_, v_doms_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_);
v_res_3515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3515_, 0, _res.v0);
}
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec(v___y_3509_);
lean_dec(v___y_3508_);
lean_dec_ref(v_doms_3507_);
lean_dec_ref(v_fvars_3506_);
return v_res_3515_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go(lean_object* v_lctx_3516_, lean_object* v_fvars_3517_, lean_object* v_doms_3518_, lean_object* v_e_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_){
_start:
{
lean_object* v___y_3527_; uint8_t v___y_3528_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_findCacheNoBVars_x3f___redArg(v_e_3519_, v_a_3521_);
v___y_3527_ = _res.v0;
v___y_3528_ = _res.v1;
}
if (v___y_3528_ == 0)
{
if (lean_obj_tag(v___y_3527_) == 1)
{
lean_object* v_val_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; 
lean_dec_ref(v_e_3519_);
v_val_3529_ = lean_ctor_get(v___y_3527_, 0);
lean_inc(v_val_3529_);
lean_dec_ref_known(v___y_3527_, 1);
v___x_3530_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0));
v___x_3531_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_finalize___boxed), 10, 3);
lean_closure_set(v___x_3531_, 0, v_fvars_3517_);
lean_closure_set(v___x_3531_, 1, v_doms_3518_);
lean_closure_set(v___x_3531_, 2, v_val_3529_);
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(v_lctx_3516_, v___x_3530_, v___x_3531_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_);
}
else
{
lean_dec(v___y_3527_);
if (lean_ptr_tag(v_e_3519_) == 7)
{
lean_object* v_binderName_3534_; lean_object* v_binderType_3535_; lean_object* v_body_3536_; uint8_t v_binderInfo_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___y_3541_; uint8_t v___y_3542_; 
v_binderName_3534_ = lean_ctor_get(v_e_3519_, 0);
lean_inc(v_binderName_3534_);
v_binderType_3535_ = lean_ctor_get(v_e_3519_, 1);
lean_inc_ref(v_binderType_3535_);
v_body_3536_ = lean_ctor_get(v_e_3519_, 2);
lean_inc_ref(v_body_3536_);
v_binderInfo_3537_ = lean_ctor_get_uint8(v_e_3519_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3519_, 3);
v___x_3538_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0));
v___x_3539_ = lean_expr_instantiate_rev(v_binderType_3535_, v_fvars_3517_);
lean_dec_ref(v_binderType_3535_);
v___x_3540_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType___boxed), 8, 1);
lean_closure_set(v___x_3540_, 0, v___x_3539_);
lean_inc_ref(v_lctx_3516_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(v_lctx_3516_, v___x_3538_, v___x_3540_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_);
v___y_3541_ = _res.v0;
v___y_3542_ = _res.v1;
}
if (v___y_3542_ == 0)
{
lean_object* v___y_3543_; uint8_t v___y_3544_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1(v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_);
v___y_3543_ = _res.v0;
v___y_3544_ = _res.v1;
}
if (v___y_3544_ == 0)
{
lean_object* v_expr_3545_; uint8_t v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; 
v_expr_3545_ = lean_ctor_get(v___y_3541_, 0);
v___x_3546_ = 0;
lean_inc_ref(v_expr_3545_);
lean_inc(v___y_3543_);
v___x_3547_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_3516_, v___y_3543_, v_binderName_3534_, v_expr_3545_, v_binderInfo_3537_, v___x_3546_);
v___x_3548_ = l_Lean_Expr_fvar___override(v___y_3543_);
v___x_3549_ = lean_array_push(v_fvars_3517_, v___x_3548_);
v___x_3550_ = lean_array_push(v_doms_3518_, v___y_3541_);
v_lctx_3516_ = v___x_3547_;
v_fvars_3517_ = v___x_3549_;
v_doms_3518_ = v___x_3550_;
v_e_3519_ = v_body_3536_;
goto _start;
}
else
{
uint8_t v_tag_3553_; 
lean_dec(v___y_3541_);
lean_dec_ref(v_body_3536_);
lean_dec(v_binderName_3534_);
lean_dec_ref(v_doms_3518_);
lean_dec_ref(v_fvars_3517_);
lean_dec_ref(v_lctx_3516_);
v_tag_3553_ = 1;
struct lean_results_1 _res = {v___y_3543_, v_tag_3553_};
return _res;
}
}
else
{
lean_dec_ref(v_body_3536_);
lean_dec(v_binderName_3534_);
lean_dec_ref(v_doms_3518_);
lean_dec_ref(v_fvars_3517_);
lean_dec_ref(v_lctx_3516_);
struct lean_results_1 _res = {v___y_3541_, v___y_3542_};
return _res;
}
}
else
{
lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___f_3556_; 
v___x_3554_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0___closed__0));
v___x_3555_ = lean_expr_instantiate_rev(v_e_3519_, v_fvars_3517_);
lean_dec_ref(v_e_3519_);
v___f_3556_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3556_, 0, v___x_3555_);
lean_closure_set(v___f_3556_, 1, v_fvars_3517_);
lean_closure_set(v___f_3556_, 2, v_doms_3518_);
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(v_lctx_3516_, v___x_3554_, v___f_3556_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_);
}
}
}
else
{
uint8_t v_tag_3559_; 
lean_dec_ref(v_e_3519_);
lean_dec_ref(v_doms_3518_);
lean_dec_ref(v_fvars_3517_);
lean_dec_ref(v_lctx_3516_);
v_tag_3559_ = 1;
struct lean_results_1 _res = {v___y_3527_, v_tag_3559_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall(lean_object* v_e_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_){
_start:
{
uint32_t v___x_3568_; uint8_t v___x_3569_; 
v___x_3568_ = 5;
v___x_3569_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip(v_e_3560_, v___x_3568_);
if (v___x_3569_ == 0)
{
lean_object* v_lctx_3570_; lean_object* v___x_3571_; 
v_lctx_3570_ = lean_ctor_get(v_a_3563_, 2);
v___x_3571_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
lean_inc_ref(v_lctx_3570_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go(v_lctx_3570_, v___x_3571_, v___x_3571_, v_e_3560_, v_a_3561_, v_a_3562_, v_a_3563_, v_a_3564_, v_a_3565_, v_a_3566_);
}
else
{
lean_object* v___x_3574_; lean_object* v___x_3575_; uint8_t v_tag_3576_; 
v___x_3574_ = lean_box(0);
v___x_3575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3575_, 0, v_e_3560_);
lean_ctor_set(v___x_3575_, 1, v___x_3574_);
v_tag_3576_ = 0;
struct lean_results_1 _res = {v___x_3575_, v_tag_3576_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall___boxed(lean_object* v_e_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_){
_start:
{
lean_object* v_res_3585_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall(v_e_3577_, v_a_3578_, v_a_3579_, v_a_3580_, v_a_3581_, v_a_3582_, v_a_3583_);
v_res_3585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3585_, 0, _res.v0);
}
lean_dec(v_a_3583_);
lean_dec_ref(v_a_3582_);
lean_dec(v_a_3581_);
lean_dec_ref(v_a_3580_);
lean_dec(v_a_3579_);
lean_dec(v_a_3578_);
return v_res_3585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__0___boxed(lean_object* v_struct_3586_, lean_object* v_e_3587_, lean_object* v_typeName_3588_, lean_object* v_idx_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_, lean_object* v___y_3596_){
_start:
{
lean_object* v_res_3597_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__0(v_struct_3586_, v_e_3587_, v_typeName_3588_, v_idx_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_, v___y_3595_);
v_res_3597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3597_, 0, _res.v0);
}
lean_dec(v___y_3595_);
lean_dec_ref(v___y_3594_);
lean_dec(v___y_3593_);
lean_dec_ref(v___y_3592_);
lean_dec(v___y_3591_);
lean_dec(v___y_3590_);
return v_res_3597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___boxed(lean_object* v_e_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_){
_start:
{
lean_object* v_res_3606_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_e_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_, v_a_3603_, v_a_3604_);
v_res_3606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3606_, 0, _res.v0);
}
lean_dec(v_a_3604_);
lean_dec_ref(v_a_3603_);
lean_dec(v_a_3602_);
lean_dec_ref(v_a_3601_);
lean_dec(v_a_3600_);
lean_dec(v_a_3599_);
return v_res_3606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__2(lean_object* v_fvars_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_){
_start:
{
lean_object* v___y_3616_; uint8_t v___y_3617_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_);
v___y_3616_ = _res.v0;
v___y_3617_ = _res.v1;
}
if (v___y_3617_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize(v_fvars_3607_, v___y_3616_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_);
}
else
{
lean_dec_ref(v_fvars_3607_);
struct lean_results_1 _res = {v___y_3616_, v___y_3617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__2___boxed(lean_object* v_fvars_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_){
_start:
{
lean_object* v_res_3629_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__2(v_fvars_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_);
v_res_3629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3629_, 0, _res.v0);
}
lean_dec(v___y_3627_);
lean_dec_ref(v___y_3626_);
lean_dec(v___y_3625_);
lean_dec_ref(v___y_3624_);
lean_dec(v___y_3623_);
lean_dec(v___y_3622_);
return v_res_3629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go(lean_object* v_lctx_3630_, lean_object* v_fvars_3631_, lean_object* v_e_3632_, lean_object* v_letFVars_3633_, lean_object* v_a_3634_, lean_object* v_a_3635_, lean_object* v_a_3636_, lean_object* v_a_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_){
_start:
{
switch(lean_ptr_tag(v_e_3632_))
{
case 6:
{
lean_object* v_binderName_3641_; lean_object* v_binderType_3642_; lean_object* v_body_3643_; uint8_t v_binderInfo_3644_; lean_object* v___x_3645_; lean_object* v___y_3646_; uint8_t v___y_3647_; 
v_binderName_3641_ = lean_ctor_get(v_e_3632_, 0);
lean_inc(v_binderName_3641_);
v_binderType_3642_ = lean_ctor_get(v_e_3632_, 1);
lean_inc_ref(v_binderType_3642_);
v_body_3643_ = lean_ctor_get(v_e_3632_, 2);
lean_inc_ref(v_body_3643_);
v_binderInfo_3644_ = lean_ctor_get_uint8(v_e_3632_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3632_, 3);
v___x_3645_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType___boxed), 8, 0);
lean_inc_ref(v_lctx_3630_);
lean_inc(v_letFVars_3633_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(v_fvars_3631_, v_letFVars_3633_, v_lctx_3630_, v___x_3645_, v_binderType_3642_, v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
v___y_3646_ = _res.v0;
v___y_3647_ = _res.v1;
}
lean_dec_ref(v_binderType_3642_);
if (v___y_3647_ == 0)
{
lean_object* v___y_3648_; uint8_t v___y_3649_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1(v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
v___y_3648_ = _res.v0;
v___y_3649_ = _res.v1;
}
if (v___y_3649_ == 0)
{
lean_object* v_expr_3650_; uint8_t v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; 
v_expr_3650_ = lean_ctor_get(v___y_3646_, 0);
lean_inc_ref(v_expr_3650_);
lean_dec(v___y_3646_);
v___x_3651_ = 0;
lean_inc(v___y_3648_);
v___x_3652_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_3630_, v___y_3648_, v_binderName_3641_, v_expr_3650_, v_binderInfo_3644_, v___x_3651_);
v___x_3653_ = l_Lean_Expr_fvar___override(v___y_3648_);
v___x_3654_ = lean_array_push(v_fvars_3631_, v___x_3653_);
v_lctx_3630_ = v___x_3652_;
v_fvars_3631_ = v___x_3654_;
v_e_3632_ = v_body_3643_;
goto _start;
}
else
{
uint8_t v_tag_3657_; 
lean_dec(v___y_3646_);
lean_dec_ref(v_body_3643_);
lean_dec(v_binderName_3641_);
lean_dec(v_letFVars_3633_);
lean_dec_ref(v_fvars_3631_);
lean_dec_ref(v_lctx_3630_);
v_tag_3657_ = 1;
struct lean_results_1 _res = {v___y_3648_, v_tag_3657_};
return _res;
}
}
else
{
lean_dec_ref(v_body_3643_);
lean_dec(v_binderName_3641_);
lean_dec(v_letFVars_3633_);
lean_dec_ref(v_fvars_3631_);
lean_dec_ref(v_lctx_3630_);
struct lean_results_1 _res = {v___y_3646_, v___y_3647_};
return _res;
}
}
case 8:
{
lean_object* v_declName_3658_; lean_object* v_type_3659_; lean_object* v_value_3660_; lean_object* v_body_3661_; uint8_t v_nondep_3662_; lean_object* v___y_3664_; lean_object* v___y_3665_; lean_object* v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3669_; lean_object* v___y_3670_; lean_object* v___y_3671_; lean_object* v___y_3672_; lean_object* v___x_3677_; lean_object* v___y_3678_; uint8_t v___y_3679_; 
v_declName_3658_ = lean_ctor_get(v_e_3632_, 0);
lean_inc(v_declName_3658_);
v_type_3659_ = lean_ctor_get(v_e_3632_, 1);
lean_inc_ref(v_type_3659_);
v_value_3660_ = lean_ctor_get(v_e_3632_, 2);
lean_inc_ref(v_value_3660_);
v_body_3661_ = lean_ctor_get(v_e_3632_, 3);
lean_inc_ref(v_body_3661_);
v_nondep_3662_ = lean_ctor_get_uint8(v_e_3632_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_3632_, 4);
v___x_3677_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitType___boxed), 8, 0);
lean_inc_ref(v_lctx_3630_);
lean_inc(v_letFVars_3633_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(v_fvars_3631_, v_letFVars_3633_, v_lctx_3630_, v___x_3677_, v_type_3659_, v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
v___y_3678_ = _res.v0;
v___y_3679_ = _res.v1;
}
lean_dec_ref(v_type_3659_);
if (v___y_3679_ == 0)
{
lean_object* v___x_3680_; lean_object* v___y_3681_; uint8_t v___y_3682_; 
v___x_3680_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___boxed), 8, 0);
lean_inc_ref(v_lctx_3630_);
lean_inc(v_letFVars_3633_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(v_fvars_3631_, v_letFVars_3633_, v_lctx_3630_, v___x_3680_, v_value_3660_, v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
v___y_3681_ = _res.v0;
v___y_3682_ = _res.v1;
}
lean_dec_ref(v_value_3660_);
if (v___y_3682_ == 0)
{
lean_object* v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v___y_3688_; lean_object* v___y_3689_; uint8_t v___x_3705_; 
v___x_3705_ = l_List_isEmpty___redArg(v_letFVars_3633_);
if (v___x_3705_ == 0)
{
lean_object* v___f_3706_; lean_object* v___y_3707_; uint8_t v___y_3708_; 
lean_inc(v___y_3678_);
lean_inc(v___y_3681_);
v___f_3706_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__1___boxed), 9, 2);
lean_closure_set(v___f_3706_, 0, v___y_3681_);
lean_closure_set(v___f_3706_, 1, v___y_3678_);
lean_inc_ref(v_lctx_3630_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg(v_lctx_3630_, v___f_3706_, v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
v___y_3707_ = _res.v0;
v___y_3708_ = _res.v1;
}
if (v___y_3708_ == 0)
{
lean_dec(v___y_3707_);
v___y_3684_ = v_a_3634_;
v___y_3685_ = v_a_3635_;
v___y_3686_ = v_a_3636_;
v___y_3687_ = v_a_3637_;
v___y_3688_ = v_a_3638_;
v___y_3689_ = v_a_3639_;
goto v___jp_3683_;
}
else
{
uint8_t v_tag_3709_; 
lean_dec(v___y_3681_);
lean_dec(v___y_3678_);
lean_dec_ref(v_body_3661_);
lean_dec(v_declName_3658_);
lean_dec(v_letFVars_3633_);
lean_dec_ref(v_fvars_3631_);
lean_dec_ref(v_lctx_3630_);
v_tag_3709_ = 1;
struct lean_results_1 _res = {v___y_3707_, v_tag_3709_};
return _res;
}
}
else
{
v___y_3684_ = v_a_3634_;
v___y_3685_ = v_a_3635_;
v___y_3686_ = v_a_3636_;
v___y_3687_ = v_a_3637_;
v___y_3688_ = v_a_3638_;
v___y_3689_ = v_a_3639_;
goto v___jp_3683_;
}
v___jp_3683_:
{
lean_object* v___y_3690_; uint8_t v___y_3691_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1(v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_);
v___y_3690_ = _res.v0;
v___y_3691_ = _res.v1;
}
if (v___y_3691_ == 0)
{
lean_object* v_expr_3692_; lean_object* v_expr_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3702_; 
v_expr_3692_ = lean_ctor_get(v___y_3678_, 0);
lean_inc_ref(v_expr_3692_);
lean_dec(v___y_3678_);
v_expr_3693_ = lean_ctor_get(v___y_3681_, 0);
v_isSharedCheck_3702_ = !lean_is_exclusive(v___y_3681_);
if (v_isSharedCheck_3702_ == 0)
{
lean_object* v_unused_3703_; 
v_unused_3703_ = lean_ctor_get(v___y_3681_, 1);
lean_dec(v_unused_3703_);
v___x_3695_ = v___y_3681_;
v_isShared_3696_ = v_isSharedCheck_3702_;
goto v_resetjp_3694_;
}
else
{
lean_inc(v_expr_3693_);
lean_dec(v___y_3681_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3702_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
uint8_t v___x_3697_; lean_object* v___x_3698_; 
v___x_3697_ = 0;
lean_inc(v___y_3690_);
v___x_3698_ = l_Lean_LocalContext_mkLetDecl(v_lctx_3630_, v___y_3690_, v_declName_3658_, v_expr_3692_, v_expr_3693_, v_nondep_3662_, v___x_3697_);
if (v_nondep_3662_ == 0)
{
lean_object* v___x_3700_; 
lean_inc(v___y_3690_);
if (v_isShared_3696_ == 0)
{
lean_ctor_set_tag(v___x_3695_, 1);
lean_ctor_set(v___x_3695_, 1, v_letFVars_3633_);
lean_ctor_set(v___x_3695_, 0, v___y_3690_);
v___x_3700_ = v___x_3695_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3701_; 
v_reuseFailAlloc_3701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3701_, 0, v___y_3690_);
lean_ctor_set(v_reuseFailAlloc_3701_, 1, v_letFVars_3633_);
v___x_3700_ = v_reuseFailAlloc_3701_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
v___y_3664_ = v___y_3685_;
v___y_3665_ = v___y_3688_;
v___y_3666_ = v___y_3687_;
v___y_3667_ = v___y_3689_;
v___y_3668_ = v___y_3686_;
v___y_3669_ = v___y_3684_;
v___y_3670_ = v___x_3698_;
v___y_3671_ = v___y_3690_;
v___y_3672_ = v___x_3700_;
goto v___jp_3663_;
}
}
else
{
lean_del_object(v___x_3695_);
v___y_3664_ = v___y_3685_;
v___y_3665_ = v___y_3688_;
v___y_3666_ = v___y_3687_;
v___y_3667_ = v___y_3689_;
v___y_3668_ = v___y_3686_;
v___y_3669_ = v___y_3684_;
v___y_3670_ = v___x_3698_;
v___y_3671_ = v___y_3690_;
v___y_3672_ = v_letFVars_3633_;
goto v___jp_3663_;
}
}
}
else
{
uint8_t v_tag_3704_; 
lean_dec(v___y_3681_);
lean_dec(v___y_3678_);
lean_dec_ref(v_body_3661_);
lean_dec(v_declName_3658_);
lean_dec(v_letFVars_3633_);
lean_dec_ref(v_fvars_3631_);
lean_dec_ref(v_lctx_3630_);
v_tag_3704_ = 1;
struct lean_results_1 _res = {v___y_3690_, v_tag_3704_};
return _res;
}
}
}
else
{
lean_dec(v___y_3678_);
lean_dec_ref(v_body_3661_);
lean_dec(v_declName_3658_);
lean_dec(v_letFVars_3633_);
lean_dec_ref(v_fvars_3631_);
lean_dec_ref(v_lctx_3630_);
struct lean_results_1 _res = {v___y_3681_, v___y_3682_};
return _res;
}
}
else
{
lean_dec_ref(v_body_3661_);
lean_dec_ref(v_value_3660_);
lean_dec(v_declName_3658_);
lean_dec(v_letFVars_3633_);
lean_dec_ref(v_fvars_3631_);
lean_dec_ref(v_lctx_3630_);
struct lean_results_1 _res = {v___y_3678_, v___y_3679_};
return _res;
}
v___jp_3663_:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = l_Lean_Expr_fvar___override(v___y_3671_);
v___x_3674_ = lean_array_push(v_fvars_3631_, v___x_3673_);
v_lctx_3630_ = v___y_3670_;
v_fvars_3631_ = v___x_3674_;
v_e_3632_ = v_body_3661_;
v_letFVars_3633_ = v___y_3672_;
v_a_3634_ = v___y_3669_;
v_a_3635_ = v___y_3664_;
v_a_3636_ = v___y_3668_;
v_a_3637_ = v___y_3666_;
v_a_3638_ = v___y_3665_;
v_a_3639_ = v___y_3667_;
goto _start;
}
}
default: 
{
lean_object* v___f_3710_; lean_object* v___y_3711_; uint8_t v___y_3712_; 
lean_inc_ref(v_fvars_3631_);
v___f_3710_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__2___boxed), 9, 1);
lean_closure_set(v___f_3710_, 0, v_fvars_3631_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___lam__0(v_fvars_3631_, v_letFVars_3633_, v_lctx_3630_, v___f_3710_, v_e_3632_, v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
v___y_3711_ = _res.v0;
v___y_3712_ = _res.v1;
}
lean_dec_ref(v_e_3632_);
lean_dec_ref(v_fvars_3631_);
struct lean_results_1 _res = {v___y_3711_, v___y_3712_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet(lean_object* v_e_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_){
_start:
{
uint32_t v___x_3721_; uint8_t v___x_3722_; 
v___x_3721_ = 5;
v___x_3722_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_canSkip(v_e_3713_, v___x_3721_);
if (v___x_3722_ == 0)
{
lean_object* v_lctx_3723_; lean_object* v___x_3724_; 
v_lctx_3723_ = lean_ctor_get(v_a_3716_, 2);
v___x_3724_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar___closed__0));
lean_inc(v_a_3714_);
lean_inc_ref(v_lctx_3723_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go(v_lctx_3723_, v___x_3724_, v_e_3713_, v_a_3714_, v_a_3714_, v_a_3715_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_);
}
else
{
lean_object* v___x_3727_; lean_object* v___x_3728_; uint8_t v_tag_3729_; 
v___x_3727_ = lean_box(0);
v___x_3728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3728_, 0, v_e_3713_);
lean_ctor_set(v___x_3728_, 1, v___x_3727_);
v_tag_3729_ = 0;
struct lean_results_1 _res = {v___x_3728_, v_tag_3729_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet___boxed(lean_object* v_e_3730_, lean_object* v_a_3731_, lean_object* v_a_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_, lean_object* v_a_3736_, lean_object* v_a_3737_){
_start:
{
lean_object* v_res_3738_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet(v_e_3730_, v_a_3731_, v_a_3732_, v_a_3733_, v_a_3734_, v_a_3735_, v_a_3736_);
v_res_3738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3738_, 0, _res.v0);
}
lean_dec(v_a_3736_);
lean_dec_ref(v_a_3735_);
lean_dec(v_a_3734_);
lean_dec_ref(v_a_3733_);
lean_dec(v_a_3732_);
lean_dec(v_a_3731_);
return v_res_3738_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(lean_object* v_e_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_){
_start:
{
switch(lean_ptr_tag(v_e_3739_))
{
case 0:
{
lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
v___x_3747_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__1, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__1_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___closed__1);
v___x_3748_ = l_Lean_MessageData_ofExpr(v_e_3739_);
v___x_3749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3749_, 0, v___x_3747_);
lean_ctor_set(v___x_3749_, 1, v___x_3748_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v___x_3749_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
case 1:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitFVar___redArg(v_e_3739_, v___y_3742_, v___y_3744_, v___y_3745_);
}
case 2:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitMVar(v_e_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
case 3:
{
lean_object* v_u_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; uint8_t v_tag_3761_; 
v_u_3756_ = lean_ctor_get(v_e_3739_, 0);
lean_inc(v_u_3756_);
v___x_3757_ = l_Lean_Level_succ___override(v_u_3756_);
v___x_3758_ = l_Lean_Expr_sort___override(v___x_3757_);
v___x_3759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3759_, 0, v___x_3758_);
v___x_3760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3760_, 0, v_e_3739_);
lean_ctor_set(v___x_3760_, 1, v___x_3759_);
v_tag_3761_ = 0;
struct lean_results_1 _res = {v___x_3760_, v_tag_3761_};
return _res;
}
case 4:
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst(v_e_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
case 5:
{
lean_object* v___x_3764_; 
lean_inc_ref(v_e_3739_);
v___x_3764_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs___boxed), 8, 1);
lean_closure_set(v___x_3764_, 0, v_e_3739_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(v_e_3739_, v___x_3764_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
case 7:
{
lean_object* v___x_3767_; 
lean_inc_ref(v_e_3739_);
v___x_3767_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall___boxed), 8, 1);
lean_closure_set(v___x_3767_, 0, v_e_3739_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(v_e_3739_, v___x_3767_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
case 9:
{
lean_object* v_a_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; uint8_t v_tag_3774_; 
v_a_3770_ = lean_ctor_get(v_e_3739_, 0);
v___x_3771_ = l_Lean_Literal_type(v_a_3770_);
v___x_3772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3772_, 0, v___x_3771_);
v___x_3773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3773_, 0, v_e_3739_);
lean_ctor_set(v___x_3773_, 1, v___x_3772_);
v_tag_3774_ = 0;
struct lean_results_1 _res = {v___x_3773_, v_tag_3774_};
return _res;
}
case 10:
{
lean_object* v_data_3775_; lean_object* v_expr_3776_; lean_object* v___y_3777_; uint8_t v___y_3778_; 
v_data_3775_ = lean_ctor_get(v_e_3739_, 0);
v_expr_3776_ = lean_ctor_get(v_e_3739_, 1);
lean_inc_ref(v_expr_3776_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_expr_3776_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
lean_object* v_expr_3779_; lean_object* v_type_x3f_3780_; lean_object* v___x_3782_; uint8_t v_isShared_3783_; uint8_t v_isSharedCheck_3794_; 
v_expr_3779_ = lean_ctor_get(v___y_3777_, 0);
v_type_x3f_3780_ = lean_ctor_get(v___y_3777_, 1);
v_isSharedCheck_3794_ = !lean_is_exclusive(v___y_3777_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3782_ = v___y_3777_;
v_isShared_3783_ = v_isSharedCheck_3794_;
goto v_resetjp_3781_;
}
else
{
lean_inc(v_type_x3f_3780_);
lean_inc(v_expr_3779_);
lean_dec(v___y_3777_);
v___x_3782_ = lean_box(0);
v_isShared_3783_ = v_isSharedCheck_3794_;
goto v_resetjp_3781_;
}
v_resetjp_3781_:
{
lean_object* v___y_3785_; size_t v___x_3790_; size_t v___x_3791_; uint8_t v___x_3792_; 
v___x_3790_ = lean_ptr_addr(v_expr_3776_);
v___x_3791_ = lean_ptr_addr(v_expr_3779_);
v___x_3792_ = lean_usize_dec_eq(v___x_3790_, v___x_3791_);
if (v___x_3792_ == 0)
{
lean_object* v___x_3793_; 
lean_inc(v_data_3775_);
lean_dec_ref_known(v_e_3739_, 2);
v___x_3793_ = l_Lean_Expr_mdata___override(v_data_3775_, v_expr_3779_);
v___y_3785_ = v___x_3793_;
goto v___jp_3784_;
}
else
{
lean_dec_ref(v_expr_3779_);
v___y_3785_ = v_e_3739_;
goto v___jp_3784_;
}
v___jp_3784_:
{
lean_object* v___x_3787_; 
if (v_isShared_3783_ == 0)
{
lean_ctor_set(v___x_3782_, 0, v___y_3785_);
v___x_3787_ = v___x_3782_;
goto v_reusejp_3786_;
}
else
{
lean_object* v_reuseFailAlloc_3789_; 
v_reuseFailAlloc_3789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3789_, 0, v___y_3785_);
lean_ctor_set(v_reuseFailAlloc_3789_, 1, v_type_x3f_3780_);
v___x_3787_ = v_reuseFailAlloc_3789_;
goto v_reusejp_3786_;
}
v_reusejp_3786_:
{
uint8_t v_tag_3788_; 
v_tag_3788_ = 0;
struct lean_results_1 _res = {v___x_3787_, v_tag_3788_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3739_, 2);
struct lean_results_1 _res = {v___y_3777_, v___y_3778_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_3795_; lean_object* v_idx_3796_; lean_object* v_struct_3797_; lean_object* v___f_3798_; 
v_typeName_3795_ = lean_ctor_get(v_e_3739_, 0);
v_idx_3796_ = lean_ctor_get(v_e_3739_, 1);
v_struct_3797_ = lean_ctor_get(v_e_3739_, 2);
lean_inc(v_idx_3796_);
lean_inc(v_typeName_3795_);
lean_inc_ref(v_e_3739_);
lean_inc_ref(v_struct_3797_);
v___f_3798_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__0___boxed), 11, 4);
lean_closure_set(v___f_3798_, 0, v_struct_3797_);
lean_closure_set(v___f_3798_, 1, v_e_3739_);
lean_closure_set(v___f_3798_, 2, v_typeName_3795_);
lean_closure_set(v___f_3798_, 3, v_idx_3796_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(v_e_3739_, v___f_3798_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
default: 
{
lean_object* v___x_3801_; 
lean_inc_ref(v_e_3739_);
v___x_3801_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet___boxed), 8, 1);
lean_closure_set(v___x_3801_, 0, v_e_3739_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_checkCache(v_e_3739_, v___x_3801_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(lean_object* v_e_3804_, lean_object* v_a_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_){
_start:
{
lean_object* v_toCold_3812_; lean_object* v_options_3813_; uint8_t v_hasTrace_3814_; 
v_toCold_3812_ = lean_ctor_get(v_a_3809_, 0);
v_options_3813_ = lean_ctor_get(v_toCold_3812_, 2);
v_hasTrace_3814_ = lean_ctor_get_uint8(v_options_3813_, sizeof(void*)*1);
if (v_hasTrace_3814_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(v_e_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
}
else
{
lean_object* v_inheritedTraceOptions_3817_; lean_object* v___f_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; uint8_t v___x_3822_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v_a_3826_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v_a_3842_; 
v_inheritedTraceOptions_3817_ = lean_ctor_get(v_toCold_3812_, 11);
lean_inc_ref(v_e_3804_);
v___f_3818_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__2___boxed), 9, 1);
lean_closure_set(v___f_3818_, 0, v_e_3804_);
v___x_3819_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3));
v___x_3820_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0));
v___x_3821_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__6);
v___x_3822_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3817_, v_options_3813_, v___x_3821_);
if (v___x_3822_ == 0)
{
lean_object* v___x_3868_; uint8_t v___x_3869_; 
v___x_3868_ = l_Lean_trace_profiler;
v___x_3869_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_options_3813_, v___x_3868_);
if (v___x_3869_ == 0)
{
lean_dec_ref(v___f_3818_);
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(v_e_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
}
else
{
goto v___jp_3852_;
}
}
else
{
goto v___jp_3852_;
}
v___jp_3823_:
{
lean_object* v___x_3827_; double v___x_3828_; double v___x_3829_; double v___x_3830_; double v___x_3831_; double v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; 
v___x_3827_ = lean_io_mono_nanos_now();
v___x_3828_ = lean_float_of_nat(v___y_3824_);
lean_dec(v___y_3824_);
v___x_3829_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3830_ = lean_float_div(v___x_3828_, v___x_3829_);
v___x_3831_ = lean_float_of_nat(v___x_3827_);
lean_dec(v___x_3827_);
v___x_3832_ = lean_float_div(v___x_3831_, v___x_3829_);
v___x_3833_ = lean_box_float(v___x_3830_);
v___x_3834_ = lean_box_float(v___x_3832_);
v___x_3835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3833_);
lean_ctor_set(v___x_3835_, 1, v___x_3834_);
v___x_3836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3836_, 0, v_a_3826_);
lean_ctor_set(v___x_3836_, 1, v___x_3835_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6(v___x_3819_, v_hasTrace_3814_, v___x_3820_, v_options_3813_, v___x_3822_, v___y_3825_, v___f_3818_, v___x_3836_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
}
v___jp_3839_:
{
lean_object* v___x_3843_; double v___x_3844_; double v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; 
v___x_3843_ = lean_io_get_num_heartbeats();
v___x_3844_ = lean_float_of_nat(v___y_3841_);
lean_dec(v___y_3841_);
v___x_3845_ = lean_float_of_nat(v___x_3843_);
lean_dec(v___x_3843_);
v___x_3846_ = lean_box_float(v___x_3844_);
v___x_3847_ = lean_box_float(v___x_3845_);
v___x_3848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3848_, 0, v___x_3846_);
lean_ctor_set(v___x_3848_, 1, v___x_3847_);
v___x_3849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3849_, 0, v_a_3842_);
lean_ctor_set(v___x_3849_, 1, v___x_3848_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6(v___x_3819_, v_hasTrace_3814_, v___x_3820_, v_options_3813_, v___x_3822_, v___y_3840_, v___f_3818_, v___x_3849_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
}
v___jp_3852_:
{
lean_object* v___y_3853_; uint8_t v___y_3854_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg(v_a_3810_);
v___y_3853_ = _res.v0;
v___y_3854_ = _res.v1;
}
if (v___y_3854_ == 0)
{
lean_object* v___x_3855_; uint8_t v___x_3856_; 
v___x_3855_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3856_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_options_3813_, v___x_3855_);
if (v___x_3856_ == 0)
{
lean_object* v___x_3857_; lean_object* v___y_3858_; uint8_t v___y_3859_; 
v___x_3857_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(v_e_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
v___y_3858_ = _res.v0;
v___y_3859_ = _res.v1;
}
if (v___y_3859_ == 0)
{
lean_object* v___x_3860_; 
v___x_3860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3860_, 0, v___y_3858_);
v___y_3824_ = v___x_3857_;
v___y_3825_ = v___y_3853_;
v_a_3826_ = v___x_3860_;
goto v___jp_3823_;
}
else
{
lean_object* v___x_3861_; 
v___x_3861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3861_, 0, v___y_3858_);
v___y_3824_ = v___x_3857_;
v___y_3825_ = v___y_3853_;
v_a_3826_ = v___x_3861_;
goto v___jp_3823_;
}
}
else
{
lean_object* v___x_3862_; lean_object* v___y_3863_; uint8_t v___y_3864_; 
v___x_3862_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(v_e_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
v___y_3863_ = _res.v0;
v___y_3864_ = _res.v1;
}
if (v___y_3864_ == 0)
{
lean_object* v___x_3865_; 
v___x_3865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3865_, 0, v___y_3863_);
v___y_3840_ = v___y_3853_;
v___y_3841_ = v___x_3862_;
v_a_3842_ = v___x_3865_;
goto v___jp_3839_;
}
else
{
lean_object* v___x_3866_; 
v___x_3866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3866_, 0, v___y_3863_);
v___y_3840_ = v___y_3853_;
v___y_3841_ = v___x_3862_;
v_a_3842_ = v___x_3866_;
goto v___jp_3839_;
}
}
}
else
{
uint8_t v_tag_3867_; 
lean_dec_ref(v___f_3818_);
lean_dec_ref(v_e_3804_);
v_tag_3867_ = 1;
struct lean_results_1 _res = {v___y_3853_, v_tag_3867_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__0(lean_object* v_struct_3872_, lean_object* v_e_3873_, lean_object* v_typeName_3874_, lean_object* v_idx_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_){
_start:
{
lean_object* v___y_3883_; uint8_t v___y_3884_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_struct_3872_, v___y_3876_, v___y_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_);
v___y_3883_ = _res.v0;
v___y_3884_ = _res.v1;
}
if (v___y_3884_ == 0)
{
return l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitProj(v_e_3873_, v_typeName_3874_, v_idx_3875_, v___y_3883_, v___y_3876_, v___y_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_);
}
else
{
lean_dec(v_idx_3875_);
lean_dec(v_typeName_3874_);
lean_dec_ref(v_e_3873_);
struct lean_results_1 _res = {v___y_3883_, v___y_3884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27___boxed(lean_object* v_e_3887_, lean_object* v_a_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_){
_start:
{
lean_object* v_res_3895_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitAppArgs_go_x27(v_e_3887_, v_a_3888_, v_a_3889_, v_a_3890_, v_a_3891_, v_a_3892_, v_a_3893_);
v_res_3895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3895_, 0, _res.v0);
}
lean_dec(v_a_3893_);
lean_dec_ref(v_a_3892_);
lean_dec(v_a_3891_);
lean_dec_ref(v_a_3890_);
lean_dec(v_a_3889_);
lean_dec(v_a_3888_);
return v_res_3895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go___boxed(lean_object* v_lctx_3896_, lean_object* v_fvars_3897_, lean_object* v_doms_3898_, lean_object* v_e_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_){
_start:
{
lean_object* v_res_3907_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitForall_go(v_lctx_3896_, v_fvars_3897_, v_doms_3898_, v_e_3899_, v_a_3900_, v_a_3901_, v_a_3902_, v_a_3903_, v_a_3904_, v_a_3905_);
v_res_3907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3907_, 0, _res.v0);
}
lean_dec(v_a_3905_);
lean_dec_ref(v_a_3904_);
lean_dec(v_a_3903_);
lean_dec_ref(v_a_3902_);
lean_dec(v_a_3901_);
lean_dec(v_a_3900_);
return v_res_3907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1___boxed(lean_object* v_e_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_){
_start:
{
lean_object* v_res_3916_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit___lam__1(v_e_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_);
v_res_3916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3916_, 0, _res.v0);
}
lean_dec(v___y_3914_);
lean_dec_ref(v___y_3913_);
lean_dec(v___y_3912_);
lean_dec_ref(v___y_3911_);
lean_dec(v___y_3910_);
lean_dec(v___y_3909_);
return v_res_3916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go___boxed(lean_object* v_lctx_3917_, lean_object* v_fvars_3918_, lean_object* v_e_3919_, lean_object* v_letFVars_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_, lean_object* v_a_3923_, lean_object* v_a_3924_, lean_object* v_a_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_){
_start:
{
lean_object* v_res_3928_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go(v_lctx_3917_, v_fvars_3918_, v_e_3919_, v_letFVars_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_, v_a_3925_, v_a_3926_);
v_res_3928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3928_, 0, _res.v0);
}
lean_dec(v_a_3926_);
lean_dec_ref(v_a_3925_);
lean_dec(v_a_3924_);
lean_dec_ref(v_a_3923_);
lean_dec(v_a_3922_);
lean_dec(v_a_3921_);
return v_res_3928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0(lean_object* v_00_u03b1_3929_, lean_object* v_lctx_3930_, lean_object* v_localInsts_3931_, lean_object* v_x_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_){
_start:
{
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___redArg(v_lctx_3930_, v_localInsts_3931_, v_x_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0___boxed(lean_object* v_00_u03b1_3942_, lean_object* v_lctx_3943_, lean_object* v_localInsts_3944_, lean_object* v_x_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_){
_start:
{
lean_object* v_res_3953_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__0(v_00_u03b1_3942_, v_lctx_3943_, v_localInsts_3944_, v_x_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_);
v_res_3953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3953_, 0, _res.v0);
}
lean_dec(v___y_3951_);
lean_dec_ref(v___y_3950_);
lean_dec(v___y_3949_);
lean_dec_ref(v___y_3948_);
lean_dec(v___y_3947_);
lean_dec(v___y_3946_);
return v_res_3953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2(lean_object* v_00_u03b1_3954_, lean_object* v_lctx_3955_, lean_object* v_x_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___redArg(v_lctx_3955_, v_x_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_, v___y_3961_, v___y_3962_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2___boxed(lean_object* v_00_u03b1_3966_, lean_object* v_lctx_3967_, lean_object* v_x_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_){
_start:
{
lean_object* v_res_3976_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__2(v_00_u03b1_3966_, v_lctx_3967_, v_x_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_);
v_res_3976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3976_, 0, _res.v0);
}
lean_dec(v___y_3974_);
lean_dec_ref(v___y_3973_);
lean_dec(v___y_3972_);
lean_dec_ref(v___y_3971_);
lean_dec(v___y_3970_);
lean_dec(v___y_3969_);
return v_res_3976_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4(lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg(v___y_3982_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___boxed(lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_){
_start:
{
lean_object* v_res_3993_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4(v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_, v___y_3991_);
v_res_3993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3993_, 0, _res.v0);
}
lean_dec(v___y_3991_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3989_);
lean_dec_ref(v___y_3988_);
lean_dec(v___y_3987_);
lean_dec(v___y_3986_);
return v_res_3993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7(lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___redArg(v___y_3999_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7___boxed(lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_){
_start:
{
lean_object* v_res_4010_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_go_spec__1_spec__7(v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_, v___y_4008_);
v_res_4010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4010_, 0, _res.v0);
}
lean_dec(v___y_4008_);
lean_dec_ref(v___y_4007_);
lean_dec(v___y_4006_);
lean_dec_ref(v___y_4005_);
lean_dec(v___y_4004_);
lean_dec(v___y_4003_);
return v_res_4010_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14(lean_object* v_00_u03b1_4011_, lean_object* v_x_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___redArg(v_x_4012_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14___boxed(lean_object* v_00_u03b1_4022_, lean_object* v_x_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_){
_start:
{
lean_object* v_res_4031_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__14(v_00_u03b1_4022_, v_x_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
v_res_4031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4031_, 0, _res.v0);
}
lean_dec(v___y_4029_);
lean_dec_ref(v___y_4028_);
lean_dec(v___y_4027_);
lean_dec_ref(v___y_4026_);
lean_dec(v___y_4025_);
lean_dec(v___y_4024_);
lean_dec_ref(v_x_4023_);
return v_res_4031_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13(lean_object* v_oldTraces_4032_, lean_object* v_data_4033_, lean_object* v_ref_4034_, lean_object* v_msg_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___redArg(v_oldTraces_4032_, v_data_4033_, v_ref_4034_, v_msg_4035_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13___boxed(lean_object* v_oldTraces_4045_, lean_object* v_data_4046_, lean_object* v_ref_4047_, lean_object* v_msg_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_){
_start:
{
lean_object* v_res_4056_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13(v_oldTraces_4045_, v_data_4046_, v_ref_4047_, v_msg_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_);
v_res_4056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4056_, 0, _res.v0);
}
lean_dec(v___y_4054_);
lean_dec_ref(v___y_4053_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec(v___y_4049_);
return v_res_4056_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4057_; lean_object* v___x_4058_; 
v___x_4057_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_4058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4058_, 0, v___x_4057_);
return v___x_4058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg(){
_start:
{
lean_object* v___x_4060_; 
v___x_4060_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___closed__0);
return v___x_4060_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg___boxed(lean_object* v___dummy_4061_){
_start:
{
lean_object* v_res_4062_; 
v_res_4062_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg();
return v_res_4062_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0(void){
_start:
{
lean_object* v___x_4063_; 
v___x_4063_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___redArg();
return v___x_4063_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2(lean_object* v_00_u03b2_4064_){
_start:
{
lean_object* v___x_4065_; 
v___x_4065_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0);
return v___x_4065_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg(lean_object* v___y_4066_){
_start:
{
lean_object* v___x_4068_; lean_object* v_traceState_4069_; lean_object* v_traces_4070_; lean_object* v___x_4071_; lean_object* v_traceState_4072_; lean_object* v_env_4073_; lean_object* v_nextMacroScope_4074_; lean_object* v_ngen_4075_; lean_object* v_auxDeclNGen_4076_; lean_object* v_cache_4077_; lean_object* v_recordedDeps_4078_; lean_object* v_messages_4079_; lean_object* v_infoState_4080_; lean_object* v_snapshotTasks_4081_; lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4102_; 
v___x_4068_ = lean_st_ref_get(v___y_4066_);
v_traceState_4069_ = lean_ctor_get(v___x_4068_, 4);
lean_inc_ref(v_traceState_4069_);
lean_dec(v___x_4068_);
v_traces_4070_ = lean_ctor_get(v_traceState_4069_, 0);
lean_inc_ref(v_traces_4070_);
lean_dec_ref(v_traceState_4069_);
v___x_4071_ = lean_st_ref_take(v___y_4066_);
v_traceState_4072_ = lean_ctor_get(v___x_4071_, 4);
v_env_4073_ = lean_ctor_get(v___x_4071_, 0);
v_nextMacroScope_4074_ = lean_ctor_get(v___x_4071_, 1);
v_ngen_4075_ = lean_ctor_get(v___x_4071_, 2);
v_auxDeclNGen_4076_ = lean_ctor_get(v___x_4071_, 3);
v_cache_4077_ = lean_ctor_get(v___x_4071_, 5);
v_recordedDeps_4078_ = lean_ctor_get(v___x_4071_, 6);
v_messages_4079_ = lean_ctor_get(v___x_4071_, 7);
v_infoState_4080_ = lean_ctor_get(v___x_4071_, 8);
v_snapshotTasks_4081_ = lean_ctor_get(v___x_4071_, 9);
v_isSharedCheck_4102_ = !lean_is_exclusive(v___x_4071_);
if (v_isSharedCheck_4102_ == 0)
{
v___x_4083_ = v___x_4071_;
v_isShared_4084_ = v_isSharedCheck_4102_;
goto v_resetjp_4082_;
}
else
{
lean_inc(v_snapshotTasks_4081_);
lean_inc(v_infoState_4080_);
lean_inc(v_messages_4079_);
lean_inc(v_recordedDeps_4078_);
lean_inc(v_cache_4077_);
lean_inc(v_traceState_4072_);
lean_inc(v_auxDeclNGen_4076_);
lean_inc(v_ngen_4075_);
lean_inc(v_nextMacroScope_4074_);
lean_inc(v_env_4073_);
lean_dec(v___x_4071_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4102_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
uint64_t v_tid_4085_; lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4100_; 
v_tid_4085_ = lean_ctor_get_uint64(v_traceState_4072_, sizeof(void*)*1);
v_isSharedCheck_4100_ = !lean_is_exclusive(v_traceState_4072_);
if (v_isSharedCheck_4100_ == 0)
{
lean_object* v_unused_4101_; 
v_unused_4101_ = lean_ctor_get(v_traceState_4072_, 0);
lean_dec(v_unused_4101_);
v___x_4087_ = v_traceState_4072_;
v_isShared_4088_ = v_isSharedCheck_4100_;
goto v_resetjp_4086_;
}
else
{
lean_dec(v_traceState_4072_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4100_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4093_; 
v___x_4089_ = lean_unsigned_to_nat(32u);
v___x_4090_ = lean_mk_empty_array_with_capacity(v___x_4089_);
lean_dec_ref(v___x_4090_);
v___x_4091_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__4___redArg___closed__1);
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 0, v___x_4091_);
v___x_4093_ = v___x_4087_;
goto v_reusejp_4092_;
}
else
{
lean_object* v_reuseFailAlloc_4099_; 
v_reuseFailAlloc_4099_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4099_, 0, v___x_4091_);
lean_ctor_set_uint64(v_reuseFailAlloc_4099_, sizeof(void*)*1, v_tid_4085_);
v___x_4093_ = v_reuseFailAlloc_4099_;
goto v_reusejp_4092_;
}
v_reusejp_4092_:
{
lean_object* v___x_4095_; 
if (v_isShared_4084_ == 0)
{
lean_ctor_set(v___x_4083_, 4, v___x_4093_);
v___x_4095_ = v___x_4083_;
goto v_reusejp_4094_;
}
else
{
lean_object* v_reuseFailAlloc_4098_; 
v_reuseFailAlloc_4098_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4098_, 0, v_env_4073_);
lean_ctor_set(v_reuseFailAlloc_4098_, 1, v_nextMacroScope_4074_);
lean_ctor_set(v_reuseFailAlloc_4098_, 2, v_ngen_4075_);
lean_ctor_set(v_reuseFailAlloc_4098_, 3, v_auxDeclNGen_4076_);
lean_ctor_set(v_reuseFailAlloc_4098_, 4, v___x_4093_);
lean_ctor_set(v_reuseFailAlloc_4098_, 5, v_cache_4077_);
lean_ctor_set(v_reuseFailAlloc_4098_, 6, v_recordedDeps_4078_);
lean_ctor_set(v_reuseFailAlloc_4098_, 7, v_messages_4079_);
lean_ctor_set(v_reuseFailAlloc_4098_, 8, v_infoState_4080_);
lean_ctor_set(v_reuseFailAlloc_4098_, 9, v_snapshotTasks_4081_);
v___x_4095_ = v_reuseFailAlloc_4098_;
goto v_reusejp_4094_;
}
v_reusejp_4094_:
{
lean_object* v___x_4096_; uint8_t v_tag_4097_; 
v___x_4096_ = lean_st_ref_put(v___y_4066_, v___x_4095_);
v_tag_4097_ = 0;
struct lean_results_1 _res = {v_traces_4070_, v_tag_4097_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg___boxed(lean_object* v___y_4103_, lean_object* v___y_4104_){
_start:
{
lean_object* v_res_4105_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg(v___y_4103_);
v_res_4105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4105_, 0, _res.v0);
}
lean_dec(v___y_4103_);
return v_res_4105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3(lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg(v___y_4109_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___boxed(lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_){
_start:
{
lean_object* v_res_4118_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3(v___y_4113_, v___y_4114_, v___y_4115_, v___y_4116_);
v_res_4118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4118_, 0, _res.v0);
}
lean_dec(v___y_4116_);
lean_dec_ref(v___y_4115_);
lean_dec(v___y_4114_);
lean_dec_ref(v___y_4113_);
return v_res_4118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0(lean_object* v_cls_4119_, lean_object* v_msg_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_){
_start:
{
lean_object* v_ref_4126_; lean_object* v___y_4127_; uint8_t v___y_4128_; lean_object* v___x_4129_; lean_object* v_traceState_4130_; lean_object* v_env_4131_; lean_object* v_nextMacroScope_4132_; lean_object* v_ngen_4133_; lean_object* v_auxDeclNGen_4134_; lean_object* v_cache_4135_; lean_object* v_recordedDeps_4136_; lean_object* v_messages_4137_; lean_object* v_infoState_4138_; lean_object* v_snapshotTasks_4139_; lean_object* v___x_4141_; uint8_t v_isShared_4142_; uint8_t v_isSharedCheck_4167_; 
v_ref_4126_ = lean_ctor_get(v___y_4123_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
v___y_4127_ = _res.v0;
v___y_4128_ = _res.v1;
}
v___x_4129_ = lean_st_ref_take(v___y_4124_);
v_traceState_4130_ = lean_ctor_get(v___x_4129_, 4);
v_env_4131_ = lean_ctor_get(v___x_4129_, 0);
v_nextMacroScope_4132_ = lean_ctor_get(v___x_4129_, 1);
v_ngen_4133_ = lean_ctor_get(v___x_4129_, 2);
v_auxDeclNGen_4134_ = lean_ctor_get(v___x_4129_, 3);
v_cache_4135_ = lean_ctor_get(v___x_4129_, 5);
v_recordedDeps_4136_ = lean_ctor_get(v___x_4129_, 6);
v_messages_4137_ = lean_ctor_get(v___x_4129_, 7);
v_infoState_4138_ = lean_ctor_get(v___x_4129_, 8);
v_snapshotTasks_4139_ = lean_ctor_get(v___x_4129_, 9);
v_isSharedCheck_4167_ = !lean_is_exclusive(v___x_4129_);
if (v_isSharedCheck_4167_ == 0)
{
v___x_4141_ = v___x_4129_;
v_isShared_4142_ = v_isSharedCheck_4167_;
goto v_resetjp_4140_;
}
else
{
lean_inc(v_snapshotTasks_4139_);
lean_inc(v_infoState_4138_);
lean_inc(v_messages_4137_);
lean_inc(v_recordedDeps_4136_);
lean_inc(v_cache_4135_);
lean_inc(v_traceState_4130_);
lean_inc(v_auxDeclNGen_4134_);
lean_inc(v_ngen_4133_);
lean_inc(v_nextMacroScope_4132_);
lean_inc(v_env_4131_);
lean_dec(v___x_4129_);
v___x_4141_ = lean_box(0);
v_isShared_4142_ = v_isSharedCheck_4167_;
goto v_resetjp_4140_;
}
v_resetjp_4140_:
{
uint64_t v_tid_4143_; lean_object* v_traces_4144_; lean_object* v___x_4146_; uint8_t v_isShared_4147_; uint8_t v_isSharedCheck_4166_; 
v_tid_4143_ = lean_ctor_get_uint64(v_traceState_4130_, sizeof(void*)*1);
v_traces_4144_ = lean_ctor_get(v_traceState_4130_, 0);
v_isSharedCheck_4166_ = !lean_is_exclusive(v_traceState_4130_);
if (v_isSharedCheck_4166_ == 0)
{
v___x_4146_ = v_traceState_4130_;
v_isShared_4147_ = v_isSharedCheck_4166_;
goto v_resetjp_4145_;
}
else
{
lean_inc(v_traces_4144_);
lean_dec(v_traceState_4130_);
v___x_4146_ = lean_box(0);
v_isShared_4147_ = v_isSharedCheck_4166_;
goto v_resetjp_4145_;
}
v_resetjp_4145_:
{
lean_object* v___x_4148_; lean_object* v___x_4149_; double v___x_4150_; uint8_t v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4159_; 
v___x_4148_ = lean_box(0);
v___x_4149_ = lean_box(0);
v___x_4150_ = lean_float_of_bits(0ULL);
v___x_4151_ = 0;
v___x_4152_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0));
v___x_4153_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4153_, 0, v_cls_4119_);
lean_ctor_set(v___x_4153_, 1, v___x_4149_);
lean_ctor_set(v___x_4153_, 2, v___x_4152_);
lean_ctor_set_float(v___x_4153_, sizeof(void*)*3, v___x_4150_);
lean_ctor_set_float(v___x_4153_, sizeof(void*)*3 + 8, v___x_4150_);
lean_ctor_set_uint8(v___x_4153_, sizeof(void*)*3 + 16, v___x_4151_);
v___x_4154_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__1));
v___x_4155_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4155_, 0, v___x_4153_);
lean_ctor_set(v___x_4155_, 1, v___y_4127_);
lean_ctor_set(v___x_4155_, 2, v___x_4154_);
lean_inc(v_ref_4126_);
v___x_4156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4156_, 0, v_ref_4126_);
lean_ctor_set(v___x_4156_, 1, v___x_4155_);
v___x_4157_ = l_Lean_PersistentArray_push___redArg(v_traces_4144_, v___x_4156_);
if (v_isShared_4147_ == 0)
{
lean_ctor_set(v___x_4146_, 0, v___x_4157_);
v___x_4159_ = v___x_4146_;
goto v_reusejp_4158_;
}
else
{
lean_object* v_reuseFailAlloc_4165_; 
v_reuseFailAlloc_4165_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4165_, 0, v___x_4157_);
lean_ctor_set_uint64(v_reuseFailAlloc_4165_, sizeof(void*)*1, v_tid_4143_);
v___x_4159_ = v_reuseFailAlloc_4165_;
goto v_reusejp_4158_;
}
v_reusejp_4158_:
{
lean_object* v___x_4161_; 
if (v_isShared_4142_ == 0)
{
lean_ctor_set(v___x_4141_, 4, v___x_4159_);
v___x_4161_ = v___x_4141_;
goto v_reusejp_4160_;
}
else
{
lean_object* v_reuseFailAlloc_4164_; 
v_reuseFailAlloc_4164_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4164_, 0, v_env_4131_);
lean_ctor_set(v_reuseFailAlloc_4164_, 1, v_nextMacroScope_4132_);
lean_ctor_set(v_reuseFailAlloc_4164_, 2, v_ngen_4133_);
lean_ctor_set(v_reuseFailAlloc_4164_, 3, v_auxDeclNGen_4134_);
lean_ctor_set(v_reuseFailAlloc_4164_, 4, v___x_4159_);
lean_ctor_set(v_reuseFailAlloc_4164_, 5, v_cache_4135_);
lean_ctor_set(v_reuseFailAlloc_4164_, 6, v_recordedDeps_4136_);
lean_ctor_set(v_reuseFailAlloc_4164_, 7, v_messages_4137_);
lean_ctor_set(v_reuseFailAlloc_4164_, 8, v_infoState_4138_);
lean_ctor_set(v_reuseFailAlloc_4164_, 9, v_snapshotTasks_4139_);
v___x_4161_ = v_reuseFailAlloc_4164_;
goto v_reusejp_4160_;
}
v_reusejp_4160_:
{
lean_object* v___x_4162_; uint8_t v_tag_4163_; 
v___x_4162_ = lean_st_ref_put(v___y_4124_, v___x_4161_);
v_tag_4163_ = 0;
struct lean_results_1 _res = {v___x_4148_, v_tag_4163_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0___boxed(lean_object* v_cls_4168_, lean_object* v_msg_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_){
_start:
{
lean_object* v_res_4175_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0(v_cls_4168_, v_msg_4169_, v___y_4170_, v___y_4171_, v___y_4172_, v___y_4173_);
v_res_4175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4175_, 0, _res.v0);
}
lean_dec(v___y_4173_);
lean_dec_ref(v___y_4172_);
lean_dec(v___y_4171_);
lean_dec_ref(v___y_4170_);
return v_res_4175_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4177_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__0));
v___x_4178_ = l_Lean_stringToMessageData(v___x_4177_);
return v___x_4178_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4180_; lean_object* v___x_4181_; 
v___x_4180_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__2));
v___x_4181_ = l_Lean_stringToMessageData(v___x_4180_);
return v___x_4181_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4183_; lean_object* v___x_4184_; 
v___x_4183_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__4));
v___x_4184_ = l_Lean_stringToMessageData(v___x_4183_);
return v___x_4184_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__7(void){
_start:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; 
v___x_4186_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__6));
v___x_4187_ = l_Lean_stringToMessageData(v___x_4186_);
return v___x_4187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0(lean_object* v___x_4188_, lean_object* v_e_4189_, lean_object* v___x_4190_, lean_object* v___x_4191_, lean_object* v_cls_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_){
_start:
{
lean_object* v___x_4198_; lean_object* v___y_4199_; uint8_t v___y_4200_; 
v___x_4198_ = lean_st_mk_ref(v___x_4188_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit(v_e_4189_, v___x_4190_, v___x_4198_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_);
v___y_4199_ = _res.v0;
v___y_4200_ = _res.v1;
}
if (v___y_4200_ == 0)
{
lean_object* v___x_4201_; lean_object* v_count_4202_; lean_object* v___x_4204_; uint8_t v_isShared_4205_; uint8_t v_isSharedCheck_4252_; 
v___x_4201_ = lean_st_ref_get(v___x_4198_);
lean_dec(v___x_4198_);
v_count_4202_ = lean_ctor_get(v___x_4201_, 0);
v_isSharedCheck_4252_ = !lean_is_exclusive(v___x_4201_);
if (v_isSharedCheck_4252_ == 0)
{
lean_object* v_unused_4253_; 
v_unused_4253_ = lean_ctor_get(v___x_4201_, 1);
lean_dec(v_unused_4253_);
v___x_4204_ = v___x_4201_;
v_isShared_4205_ = v_isSharedCheck_4252_;
goto v_resetjp_4203_;
}
else
{
lean_inc(v_count_4202_);
lean_dec(v___x_4201_);
v___x_4204_ = lean_box(0);
v_isShared_4205_ = v_isSharedCheck_4252_;
goto v_resetjp_4203_;
}
v_resetjp_4203_:
{
uint8_t v___x_4226_; 
v___x_4226_ = lean_nat_dec_eq(v_count_4202_, v___x_4191_);
if (v___x_4226_ == 0)
{
lean_object* v_toCold_4227_; lean_object* v_options_4228_; uint8_t v_hasTrace_4229_; 
v_toCold_4227_ = lean_ctor_get(v___y_4195_, 0);
v_options_4228_ = lean_ctor_get(v_toCold_4227_, 2);
v_hasTrace_4229_ = lean_ctor_get_uint8(v_options_4228_, sizeof(void*)*1);
if (v_hasTrace_4229_ == 0)
{
lean_dec(v_cls_4192_);
goto v___jp_4206_;
}
else
{
lean_object* v_inheritedTraceOptions_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; uint8_t v___x_4233_; 
v_inheritedTraceOptions_4230_ = lean_ctor_get(v_toCold_4227_, 11);
v___x_4231_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5));
lean_inc(v_cls_4192_);
v___x_4232_ = l_Lean_Name_append(v___x_4231_, v_cls_4192_);
v___x_4233_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4230_, v_options_4228_, v___x_4232_);
lean_dec(v___x_4232_);
if (v___x_4233_ == 0)
{
lean_dec(v_cls_4192_);
goto v___jp_4206_;
}
else
{
lean_object* v_expr_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___y_4238_; uint8_t v___y_4239_; 
v_expr_4234_ = lean_ctor_get(v___y_4199_, 0);
v___x_4235_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__5, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__5_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__5);
lean_inc_ref(v_expr_4234_);
v___x_4236_ = l_Lean_indentExpr(v_expr_4234_);
v___x_4237_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4237_, 0, v___x_4235_);
lean_ctor_set(v___x_4237_, 1, v___x_4236_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0(v_cls_4192_, v___x_4237_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_);
v___y_4238_ = _res.v0;
v___y_4239_ = _res.v1;
}
if (v___y_4239_ == 0)
{
lean_dec(v___y_4238_);
goto v___jp_4206_;
}
else
{
uint8_t v_tag_4240_; 
lean_del_object(v___x_4204_);
lean_dec(v_count_4202_);
lean_dec(v___y_4199_);
v_tag_4240_ = 1;
struct lean_results_1 _res = {v___y_4238_, v_tag_4240_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_4241_; lean_object* v_options_4242_; uint8_t v_hasTrace_4243_; 
v_toCold_4241_ = lean_ctor_get(v___y_4195_, 0);
v_options_4242_ = lean_ctor_get(v_toCold_4241_, 2);
v_hasTrace_4243_ = lean_ctor_get_uint8(v_options_4242_, sizeof(void*)*1);
if (v_hasTrace_4243_ == 0)
{
lean_dec(v_cls_4192_);
goto v___jp_4206_;
}
else
{
lean_object* v_inheritedTraceOptions_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; uint8_t v___x_4247_; 
v_inheritedTraceOptions_4244_ = lean_ctor_get(v_toCold_4241_, 11);
v___x_4245_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5));
lean_inc(v_cls_4192_);
v___x_4246_ = l_Lean_Name_append(v___x_4245_, v_cls_4192_);
v___x_4247_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4244_, v_options_4242_, v___x_4246_);
lean_dec(v___x_4246_);
if (v___x_4247_ == 0)
{
lean_dec(v_cls_4192_);
goto v___jp_4206_;
}
else
{
lean_object* v___x_4248_; lean_object* v___y_4249_; uint8_t v___y_4250_; 
v___x_4248_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__7, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__7_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__7);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__0(v_cls_4192_, v___x_4248_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_);
v___y_4249_ = _res.v0;
v___y_4250_ = _res.v1;
}
if (v___y_4250_ == 0)
{
lean_dec(v___y_4249_);
goto v___jp_4206_;
}
else
{
uint8_t v_tag_4251_; 
lean_del_object(v___x_4204_);
lean_dec(v_count_4202_);
lean_dec(v___y_4199_);
v_tag_4251_ = 1;
struct lean_results_1 _res = {v___y_4249_, v_tag_4251_};
return _res;
}
}
}
}
v___jp_4206_:
{
lean_object* v_expr_4207_; lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4224_; 
v_expr_4207_ = lean_ctor_get(v___y_4199_, 0);
v_isSharedCheck_4224_ = !lean_is_exclusive(v___y_4199_);
if (v_isSharedCheck_4224_ == 0)
{
lean_object* v_unused_4225_; 
v_unused_4225_ = lean_ctor_get(v___y_4199_, 1);
lean_dec(v_unused_4225_);
v___x_4209_ = v___y_4199_;
v_isShared_4210_ = v_isSharedCheck_4224_;
goto v_resetjp_4208_;
}
else
{
lean_inc(v_expr_4207_);
lean_dec(v___y_4199_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4224_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4216_; 
v___x_4211_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__1, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__1_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__1);
v___x_4212_ = l_Nat_reprFast(v_count_4202_);
lean_dec(v_count_4202_);
v___x_4213_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4213_, 0, v___x_4212_);
v___x_4214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4214_, 0, v___x_4213_);
if (v_isShared_4210_ == 0)
{
lean_ctor_set_tag(v___x_4209_, 8);
lean_ctor_set(v___x_4209_, 1, v___x_4214_);
lean_ctor_set(v___x_4209_, 0, v___x_4211_);
v___x_4216_ = v___x_4209_;
goto v_reusejp_4215_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v___x_4211_);
lean_ctor_set(v_reuseFailAlloc_4223_, 1, v___x_4214_);
v___x_4216_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4215_;
}
v_reusejp_4215_:
{
lean_object* v___x_4217_; lean_object* v___x_4219_; 
v___x_4217_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___closed__3);
if (v_isShared_4205_ == 0)
{
lean_ctor_set_tag(v___x_4204_, 8);
lean_ctor_set(v___x_4204_, 1, v___x_4217_);
lean_ctor_set(v___x_4204_, 0, v___x_4216_);
v___x_4219_ = v___x_4204_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4222_; 
v_reuseFailAlloc_4222_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4222_, 0, v___x_4216_);
lean_ctor_set(v_reuseFailAlloc_4222_, 1, v___x_4217_);
v___x_4219_ = v_reuseFailAlloc_4222_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
lean_object* v___x_4220_; uint8_t v_tag_4221_; 
v___x_4220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4220_, 0, v_expr_4207_);
lean_ctor_set(v___x_4220_, 1, v___x_4219_);
v_tag_4221_ = 0;
struct lean_results_1 _res = {v___x_4220_, v_tag_4221_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_4254_; 
lean_dec(v___x_4198_);
lean_dec(v_cls_4192_);
v_tag_4254_ = 1;
struct lean_results_1 _res = {v___y_4199_, v_tag_4254_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___boxed(lean_object* v___x_4255_, lean_object* v_e_4256_, lean_object* v___x_4257_, lean_object* v___x_4258_, lean_object* v_cls_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_){
_start:
{
lean_object* v_res_4265_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0(v___x_4255_, v_e_4256_, v___x_4257_, v___x_4258_, v_cls_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_);
v_res_4265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4265_, 0, _res.v0);
}
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
lean_dec(v___y_4261_);
lean_dec_ref(v___y_4260_);
lean_dec(v___x_4258_);
lean_dec(v___x_4257_);
return v_res_4265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(uint8_t v___x_4266_, lean_object* v___f_4267_, lean_object* v___y_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_, lean_object* v___y_4271_){
_start:
{
lean_object* v___x_4319_; uint8_t v_beta_4320_; 
v___x_4319_ = l_Lean_Meta_Context_config(v___y_4268_);
v_beta_4320_ = lean_ctor_get_uint8(v___x_4319_, 13);
if (v_beta_4320_ == 0)
{
lean_dec_ref(v___x_4319_);
goto v___jp_4273_;
}
else
{
uint8_t v_iota_4321_; 
v_iota_4321_ = lean_ctor_get_uint8(v___x_4319_, 12);
if (v_iota_4321_ == 0)
{
lean_dec_ref(v___x_4319_);
goto v___jp_4273_;
}
else
{
uint8_t v_zeta_4322_; 
v_zeta_4322_ = lean_ctor_get_uint8(v___x_4319_, 15);
if (v_zeta_4322_ == 0)
{
lean_dec_ref(v___x_4319_);
goto v___jp_4273_;
}
else
{
uint8_t v_zetaHave_4323_; 
v_zetaHave_4323_ = lean_ctor_get_uint8(v___x_4319_, 18);
if (v_zetaHave_4323_ == 0)
{
lean_dec_ref(v___x_4319_);
goto v___jp_4273_;
}
else
{
uint8_t v_zetaDelta_4324_; 
v_zetaDelta_4324_ = lean_ctor_get_uint8(v___x_4319_, 16);
if (v_zetaDelta_4324_ == 0)
{
lean_dec_ref(v___x_4319_);
goto v___jp_4273_;
}
else
{
uint8_t v_etaStruct_4325_; uint8_t v_proj_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; uint8_t v___x_4330_; 
v_etaStruct_4325_ = lean_ctor_get_uint8(v___x_4319_, 10);
v_proj_4326_ = lean_ctor_get_uint8(v___x_4319_, 14);
lean_dec_ref(v___x_4319_);
v___x_4327_ = lean_box(v_proj_4326_);
v___x_4328_ = lean_obj_tag_nat(v___x_4327_);
lean_dec(v___x_4327_);
v___x_4329_ = lean_unsigned_to_nat(2u);
v___x_4330_ = lean_nat_dec_eq(v___x_4328_, v___x_4329_);
if (v___x_4330_ == 0)
{
goto v___jp_4273_;
}
else
{
uint8_t v___x_4331_; uint8_t v___x_4332_; 
v___x_4331_ = 0;
v___x_4332_ = l_Lean_Meta_instBEqEtaStructMode_beq(v_etaStruct_4325_, v___x_4331_);
if (v___x_4332_ == 0)
{
goto v___jp_4273_;
}
else
{
lean_object* v___x_4333_; 
v___x_4333_ = lean_apply_5(v___f_4267_, v___y_4268_, v___y_4269_, v___y_4270_, v___y_4271_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4333_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4333_);
lean_dec_ref(v___x_4333_);
return _res;
}
}
}
}
}
}
}
v___jp_4273_:
{
lean_object* v___x_4274_; uint8_t v_foApprox_4275_; uint8_t v_ctxApprox_4276_; uint8_t v_quasiPatternApprox_4277_; uint8_t v_constApprox_4278_; uint8_t v_isDefEqStuckEx_4279_; uint8_t v_unificationHints_4280_; uint8_t v_proofIrrelevance_4281_; uint8_t v_assignSyntheticOpaque_4282_; uint8_t v_offsetCnstrs_4283_; uint8_t v_transparency_4284_; uint8_t v_univApprox_4285_; uint8_t v_zetaUnused_4286_; uint8_t v_canUnfoldPredicateConfig_4287_; uint8_t v_stringLitToCtor_4288_; lean_object* v___x_4290_; uint8_t v_isShared_4291_; uint8_t v_isSharedCheck_4318_; 
v___x_4274_ = l_Lean_Meta_Context_config(v___y_4268_);
v_foApprox_4275_ = lean_ctor_get_uint8(v___x_4274_, 0);
v_ctxApprox_4276_ = lean_ctor_get_uint8(v___x_4274_, 1);
v_quasiPatternApprox_4277_ = lean_ctor_get_uint8(v___x_4274_, 2);
v_constApprox_4278_ = lean_ctor_get_uint8(v___x_4274_, 3);
v_isDefEqStuckEx_4279_ = lean_ctor_get_uint8(v___x_4274_, 4);
v_unificationHints_4280_ = lean_ctor_get_uint8(v___x_4274_, 5);
v_proofIrrelevance_4281_ = lean_ctor_get_uint8(v___x_4274_, 6);
v_assignSyntheticOpaque_4282_ = lean_ctor_get_uint8(v___x_4274_, 7);
v_offsetCnstrs_4283_ = lean_ctor_get_uint8(v___x_4274_, 8);
v_transparency_4284_ = lean_ctor_get_uint8(v___x_4274_, 9);
v_univApprox_4285_ = lean_ctor_get_uint8(v___x_4274_, 11);
v_zetaUnused_4286_ = lean_ctor_get_uint8(v___x_4274_, 17);
v_canUnfoldPredicateConfig_4287_ = lean_ctor_get_uint8(v___x_4274_, 19);
v_stringLitToCtor_4288_ = lean_ctor_get_uint8(v___x_4274_, 20);
v_isSharedCheck_4318_ = !lean_is_exclusive(v___x_4274_);
if (v_isSharedCheck_4318_ == 0)
{
v___x_4290_ = v___x_4274_;
v_isShared_4291_ = v_isSharedCheck_4318_;
goto v_resetjp_4289_;
}
else
{
lean_dec(v___x_4274_);
v___x_4290_ = lean_box(0);
v_isShared_4291_ = v_isSharedCheck_4318_;
goto v_resetjp_4289_;
}
v_resetjp_4289_:
{
uint8_t v___x_4292_; uint8_t v___x_4293_; lean_object* v___x_4295_; 
v___x_4292_ = 0;
v___x_4293_ = 2;
if (v_isShared_4291_ == 0)
{
v___x_4295_ = v___x_4290_;
goto v_reusejp_4294_;
}
else
{
lean_object* v_reuseFailAlloc_4317_; 
v_reuseFailAlloc_4317_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 0, v_foApprox_4275_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 1, v_ctxApprox_4276_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 2, v_quasiPatternApprox_4277_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 3, v_constApprox_4278_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 4, v_isDefEqStuckEx_4279_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 5, v_unificationHints_4280_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 6, v_proofIrrelevance_4281_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 7, v_assignSyntheticOpaque_4282_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 8, v_offsetCnstrs_4283_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 9, v_transparency_4284_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 11, v_univApprox_4285_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 17, v_zetaUnused_4286_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 19, v_canUnfoldPredicateConfig_4287_);
lean_ctor_set_uint8(v_reuseFailAlloc_4317_, 20, v_stringLitToCtor_4288_);
v___x_4295_ = v_reuseFailAlloc_4317_;
goto v_reusejp_4294_;
}
v_reusejp_4294_:
{
uint8_t v_trackZetaDelta_4296_; lean_object* v_zetaDeltaSet_4297_; lean_object* v_lctx_4298_; lean_object* v_localInstances_4299_; lean_object* v_defEqCtx_x3f_4300_; lean_object* v_synthPendingDepth_4301_; lean_object* v_customCanUnfoldPredicate_x3f_4302_; uint8_t v_univApprox_4303_; uint8_t v_inTypeClassResolution_4304_; uint8_t v_cacheInferType_4305_; lean_object* v___x_4307_; uint8_t v_isShared_4308_; uint8_t v_isSharedCheck_4315_; 
lean_ctor_set_uint8(v___x_4295_, 10, v___x_4292_);
lean_ctor_set_uint8(v___x_4295_, 12, v___x_4266_);
lean_ctor_set_uint8(v___x_4295_, 13, v___x_4266_);
lean_ctor_set_uint8(v___x_4295_, 14, v___x_4293_);
lean_ctor_set_uint8(v___x_4295_, 15, v___x_4266_);
lean_ctor_set_uint8(v___x_4295_, 16, v___x_4266_);
lean_ctor_set_uint8(v___x_4295_, 18, v___x_4266_);
v_trackZetaDelta_4296_ = lean_ctor_get_uint8(v___y_4268_, sizeof(void*)*7);
v_zetaDeltaSet_4297_ = lean_ctor_get(v___y_4268_, 1);
v_lctx_4298_ = lean_ctor_get(v___y_4268_, 2);
v_localInstances_4299_ = lean_ctor_get(v___y_4268_, 3);
v_defEqCtx_x3f_4300_ = lean_ctor_get(v___y_4268_, 4);
v_synthPendingDepth_4301_ = lean_ctor_get(v___y_4268_, 5);
v_customCanUnfoldPredicate_x3f_4302_ = lean_ctor_get(v___y_4268_, 6);
v_univApprox_4303_ = lean_ctor_get_uint8(v___y_4268_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4304_ = lean_ctor_get_uint8(v___y_4268_, sizeof(void*)*7 + 2);
v_cacheInferType_4305_ = lean_ctor_get_uint8(v___y_4268_, sizeof(void*)*7 + 3);
v_isSharedCheck_4315_ = !lean_is_exclusive(v___y_4268_);
if (v_isSharedCheck_4315_ == 0)
{
lean_object* v_unused_4316_; 
v_unused_4316_ = lean_ctor_get(v___y_4268_, 0);
lean_dec(v_unused_4316_);
v___x_4307_ = v___y_4268_;
v_isShared_4308_ = v_isSharedCheck_4315_;
goto v_resetjp_4306_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_4302_);
lean_inc(v_synthPendingDepth_4301_);
lean_inc(v_defEqCtx_x3f_4300_);
lean_inc(v_localInstances_4299_);
lean_inc(v_lctx_4298_);
lean_inc(v_zetaDeltaSet_4297_);
lean_dec(v___y_4268_);
v___x_4307_ = lean_box(0);
v_isShared_4308_ = v_isSharedCheck_4315_;
goto v_resetjp_4306_;
}
v_resetjp_4306_:
{
uint64_t v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4312_; 
v___x_4309_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4295_);
v___x_4310_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4310_, 0, v___x_4295_);
lean_ctor_set_uint64(v___x_4310_, sizeof(void*)*1, v___x_4309_);
if (v_isShared_4308_ == 0)
{
lean_ctor_set(v___x_4307_, 0, v___x_4310_);
v___x_4312_ = v___x_4307_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v___x_4310_);
lean_ctor_set(v_reuseFailAlloc_4314_, 1, v_zetaDeltaSet_4297_);
lean_ctor_set(v_reuseFailAlloc_4314_, 2, v_lctx_4298_);
lean_ctor_set(v_reuseFailAlloc_4314_, 3, v_localInstances_4299_);
lean_ctor_set(v_reuseFailAlloc_4314_, 4, v_defEqCtx_x3f_4300_);
lean_ctor_set(v_reuseFailAlloc_4314_, 5, v_synthPendingDepth_4301_);
lean_ctor_set(v_reuseFailAlloc_4314_, 6, v_customCanUnfoldPredicate_x3f_4302_);
lean_ctor_set_uint8(v_reuseFailAlloc_4314_, sizeof(void*)*7, v_trackZetaDelta_4296_);
lean_ctor_set_uint8(v_reuseFailAlloc_4314_, sizeof(void*)*7 + 1, v_univApprox_4303_);
lean_ctor_set_uint8(v_reuseFailAlloc_4314_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4304_);
lean_ctor_set_uint8(v_reuseFailAlloc_4314_, sizeof(void*)*7 + 3, v_cacheInferType_4305_);
v___x_4312_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
lean_object* v___x_4313_; 
v___x_4313_ = lean_apply_5(v___f_4267_, v___x_4312_, v___y_4269_, v___y_4270_, v___y_4271_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4313_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4313_);
lean_dec_ref(v___x_4313_);
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1___boxed(lean_object* v___x_4334_, lean_object* v___f_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_){
_start:
{
uint8_t v___x_12328__boxed_4341_; lean_object* v_res_4342_; 
v___x_12328__boxed_4341_ = lean_unbox(v___x_4334_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(v___x_12328__boxed_4341_, v___f_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_);
v_res_4342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4342_, 0, _res.v0);
}
return v_res_4342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2(lean_object* v___y_4343_, lean_object* v_cache_4344_, lean_object* v_a_x3f_4345_){
_start:
{
lean_object* v___x_4347_; lean_object* v_mctx_4348_; lean_object* v_zetaDeltaFVarIds_4349_; lean_object* v_postponed_4350_; lean_object* v_diag_4351_; lean_object* v___x_4353_; uint8_t v_isShared_4354_; uint8_t v_isSharedCheck_4361_; 
v___x_4347_ = lean_st_ref_take(v___y_4343_);
v_mctx_4348_ = lean_ctor_get(v___x_4347_, 0);
v_zetaDeltaFVarIds_4349_ = lean_ctor_get(v___x_4347_, 2);
v_postponed_4350_ = lean_ctor_get(v___x_4347_, 3);
v_diag_4351_ = lean_ctor_get(v___x_4347_, 4);
v_isSharedCheck_4361_ = !lean_is_exclusive(v___x_4347_);
if (v_isSharedCheck_4361_ == 0)
{
lean_object* v_unused_4362_; 
v_unused_4362_ = lean_ctor_get(v___x_4347_, 1);
lean_dec(v_unused_4362_);
v___x_4353_ = v___x_4347_;
v_isShared_4354_ = v_isSharedCheck_4361_;
goto v_resetjp_4352_;
}
else
{
lean_inc(v_diag_4351_);
lean_inc(v_postponed_4350_);
lean_inc(v_zetaDeltaFVarIds_4349_);
lean_inc(v_mctx_4348_);
lean_dec(v___x_4347_);
v___x_4353_ = lean_box(0);
v_isShared_4354_ = v_isSharedCheck_4361_;
goto v_resetjp_4352_;
}
v_resetjp_4352_:
{
lean_object* v___x_4355_; lean_object* v___x_4357_; 
v___x_4355_ = lean_box(0);
if (v_isShared_4354_ == 0)
{
lean_ctor_set(v___x_4353_, 1, v_cache_4344_);
v___x_4357_ = v___x_4353_;
goto v_reusejp_4356_;
}
else
{
lean_object* v_reuseFailAlloc_4360_; 
v_reuseFailAlloc_4360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4360_, 0, v_mctx_4348_);
lean_ctor_set(v_reuseFailAlloc_4360_, 1, v_cache_4344_);
lean_ctor_set(v_reuseFailAlloc_4360_, 2, v_zetaDeltaFVarIds_4349_);
lean_ctor_set(v_reuseFailAlloc_4360_, 3, v_postponed_4350_);
lean_ctor_set(v_reuseFailAlloc_4360_, 4, v_diag_4351_);
v___x_4357_ = v_reuseFailAlloc_4360_;
goto v_reusejp_4356_;
}
v_reusejp_4356_:
{
lean_object* v___x_4358_; uint8_t v_tag_4359_; 
v___x_4358_ = lean_st_ref_put(v___y_4343_, v___x_4357_);
v_tag_4359_ = 0;
struct lean_results_1 _res = {v___x_4355_, v_tag_4359_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2___boxed(lean_object* v___y_4363_, lean_object* v_cache_4364_, lean_object* v_a_x3f_4365_, lean_object* v___y_4366_){
_start:
{
lean_object* v_res_4367_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2(v___y_4363_, v_cache_4364_, v_a_x3f_4365_);
v_res_4367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4367_, 0, _res.v0);
}
lean_dec(v_a_x3f_4365_);
lean_dec(v___y_4363_);
return v_res_4367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3(lean_object* v___y_4368_, lean_object* v_zetaDeltaFVarIds_4369_, lean_object* v_a_x3f_4370_){
_start:
{
lean_object* v___x_4372_; lean_object* v_mctx_4373_; lean_object* v_cache_4374_; lean_object* v_postponed_4375_; lean_object* v_diag_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4386_; 
v___x_4372_ = lean_st_ref_take(v___y_4368_);
v_mctx_4373_ = lean_ctor_get(v___x_4372_, 0);
v_cache_4374_ = lean_ctor_get(v___x_4372_, 1);
v_postponed_4375_ = lean_ctor_get(v___x_4372_, 3);
v_diag_4376_ = lean_ctor_get(v___x_4372_, 4);
v_isSharedCheck_4386_ = !lean_is_exclusive(v___x_4372_);
if (v_isSharedCheck_4386_ == 0)
{
lean_object* v_unused_4387_; 
v_unused_4387_ = lean_ctor_get(v___x_4372_, 2);
lean_dec(v_unused_4387_);
v___x_4378_ = v___x_4372_;
v_isShared_4379_ = v_isSharedCheck_4386_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_diag_4376_);
lean_inc(v_postponed_4375_);
lean_inc(v_cache_4374_);
lean_inc(v_mctx_4373_);
lean_dec(v___x_4372_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4386_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4380_; lean_object* v___x_4382_; 
v___x_4380_ = lean_box(0);
if (v_isShared_4379_ == 0)
{
lean_ctor_set(v___x_4378_, 2, v_zetaDeltaFVarIds_4369_);
v___x_4382_ = v___x_4378_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4385_; 
v_reuseFailAlloc_4385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4385_, 0, v_mctx_4373_);
lean_ctor_set(v_reuseFailAlloc_4385_, 1, v_cache_4374_);
lean_ctor_set(v_reuseFailAlloc_4385_, 2, v_zetaDeltaFVarIds_4369_);
lean_ctor_set(v_reuseFailAlloc_4385_, 3, v_postponed_4375_);
lean_ctor_set(v_reuseFailAlloc_4385_, 4, v_diag_4376_);
v___x_4382_ = v_reuseFailAlloc_4385_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
lean_object* v___x_4383_; uint8_t v_tag_4384_; 
v___x_4383_ = lean_st_ref_put(v___y_4368_, v___x_4382_);
v_tag_4384_ = 0;
struct lean_results_1 _res = {v___x_4380_, v_tag_4384_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3___boxed(lean_object* v___y_4388_, lean_object* v_zetaDeltaFVarIds_4389_, lean_object* v_a_x3f_4390_, lean_object* v___y_4391_){
_start:
{
lean_object* v_res_4392_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3(v___y_4388_, v_zetaDeltaFVarIds_4389_, v_a_x3f_4390_);
v_res_4392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4392_, 0, _res.v0);
}
lean_dec(v_a_x3f_4390_);
lean_dec(v___y_4388_);
return v_res_4392_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4393_; lean_object* v___x_4394_; 
v___x_4393_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_4394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4394_, 0, v___x_4393_);
return v___x_4394_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_4396_; 
v___x_4396_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___closed__0);
return v___x_4396_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg();
return v_res_4398_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__3(void){
_start:
{
lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; 
v___x_4404_ = lean_box(0);
v___x_4405_ = lean_unsigned_to_nat(16u);
v___x_4406_ = lean_mk_array(v___x_4405_, v___x_4404_);
return v___x_4406_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__4(void){
_start:
{
lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; 
v___x_4407_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__3, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__3_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__3);
v___x_4408_ = lean_unsigned_to_nat(0u);
v___x_4409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4409_, 0, v___x_4408_);
lean_ctor_set(v___x_4409_, 1, v___x_4407_);
return v___x_4409_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__5(void){
_start:
{
lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; 
v___x_4410_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__4, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__4_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__4);
v___x_4411_ = lean_unsigned_to_nat(0u);
v___x_4412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4412_, 0, v___x_4411_);
lean_ctor_set(v___x_4412_, 1, v___x_4410_);
return v___x_4412_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6(void){
_start:
{
lean_object* v___x_4413_; 
v___x_4413_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1___redArg();
return v___x_4413_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7(void){
_start:
{
lean_object* v___x_4414_; lean_object* v___x_4415_; 
v___x_4414_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_4415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4415_, 0, v___x_4414_);
return v___x_4415_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__8(void){
_start:
{
lean_object* v___x_4416_; lean_object* v___x_4417_; 
v___x_4416_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7);
v___x_4417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4417_, 0, v___x_4416_);
lean_ctor_set(v___x_4417_, 1, v___x_4416_);
return v___x_4417_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__9(void){
_start:
{
lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; 
v___x_4418_ = lean_unsigned_to_nat(0u);
v___x_4419_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7);
v___x_4420_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4420_, 0, v___x_4419_);
lean_ctor_set(v___x_4420_, 1, v___x_4419_);
lean_ctor_set(v___x_4420_, 2, v___x_4418_);
return v___x_4420_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10(void){
_start:
{
lean_object* v___x_4421_; lean_object* v___x_4422_; 
v___x_4421_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0);
v___x_4422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4422_, 0, v___x_4421_);
lean_ctor_set(v___x_4422_, 1, v___x_4421_);
return v___x_4422_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__11(void){
_start:
{
lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; 
v___x_4423_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0);
v___x_4424_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10);
v___x_4425_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__9, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__9_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__9);
v___x_4426_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__8, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__8_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__8);
v___x_4427_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__7);
v___x_4428_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6);
v___x_4429_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4429_, 0, v___x_4428_);
lean_ctor_set(v___x_4429_, 1, v___x_4427_);
lean_ctor_set(v___x_4429_, 2, v___x_4426_);
lean_ctor_set(v___x_4429_, 3, v___x_4427_);
lean_ctor_set(v___x_4429_, 4, v___x_4427_);
lean_ctor_set(v___x_4429_, 5, v___x_4427_);
lean_ctor_set(v___x_4429_, 6, v___x_4425_);
lean_ctor_set(v___x_4429_, 7, v___x_4424_);
lean_ctor_set(v___x_4429_, 8, v___x_4423_);
return v___x_4429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(uint8_t v___x_4430_, lean_object* v_e_4431_, lean_object* v_cls_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_){
_start:
{
if (v___x_4430_ == 0)
{
lean_object* v___x_4438_; lean_object* v___x_4439_; uint8_t v_tag_4440_; 
lean_dec(v_cls_4432_);
v___x_4438_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__2));
v___x_4439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4439_, 0, v_e_4431_);
lean_ctor_set(v___x_4439_, 1, v___x_4438_);
v_tag_4440_ = 0;
struct lean_results_1 _res = {v___x_4439_, v_tag_4440_};
return _res;
}
else
{
uint8_t v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___f_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v_cache_4448_; lean_object* v_a_4450_; lean_object* v___x_4455_; lean_object* v_mctx_4456_; lean_object* v_zetaDeltaFVarIds_4457_; lean_object* v_postponed_4458_; lean_object* v_diag_4459_; lean_object* v___x_4461_; uint8_t v_isShared_4462_; uint8_t v_isSharedCheck_4533_; 
v___x_4441_ = 0;
v___x_4442_ = lean_box(0);
v___x_4443_ = lean_unsigned_to_nat(0u);
v___x_4444_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__5, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__5_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__5);
v___f_4445_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__0___boxed), 10, 5);
lean_closure_set(v___f_4445_, 0, v___x_4444_);
lean_closure_set(v___f_4445_, 1, v_e_4431_);
lean_closure_set(v___f_4445_, 2, v___x_4442_);
lean_closure_set(v___f_4445_, 3, v___x_4443_);
lean_closure_set(v___f_4445_, 4, v_cls_4432_);
v___x_4446_ = lean_box(1);
v___x_4447_ = lean_st_ref_get(v___y_4434_);
v_cache_4448_ = lean_ctor_get(v___x_4447_, 1);
lean_inc_ref(v_cache_4448_);
lean_dec(v___x_4447_);
v___x_4455_ = lean_st_ref_take(v___y_4434_);
v_mctx_4456_ = lean_ctor_get(v___x_4455_, 0);
v_zetaDeltaFVarIds_4457_ = lean_ctor_get(v___x_4455_, 2);
v_postponed_4458_ = lean_ctor_get(v___x_4455_, 3);
v_diag_4459_ = lean_ctor_get(v___x_4455_, 4);
v_isSharedCheck_4533_ = !lean_is_exclusive(v___x_4455_);
if (v_isSharedCheck_4533_ == 0)
{
lean_object* v_unused_4534_; 
v_unused_4534_ = lean_ctor_get(v___x_4455_, 1);
lean_dec(v_unused_4534_);
v___x_4461_ = v___x_4455_;
v_isShared_4462_ = v_isSharedCheck_4533_;
goto v_resetjp_4460_;
}
else
{
lean_inc(v_diag_4459_);
lean_inc(v_postponed_4458_);
lean_inc(v_zetaDeltaFVarIds_4457_);
lean_inc(v_mctx_4456_);
lean_dec(v___x_4455_);
v___x_4461_ = lean_box(0);
v_isShared_4462_ = v_isSharedCheck_4533_;
goto v_resetjp_4460_;
}
v___jp_4449_:
{
lean_object* v___x_4451_; lean_object* v___y_4452_; uint8_t v___y_4453_; uint8_t v_tag_4454_; 
v___x_4451_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2(v___y_4434_, v_cache_4448_, v___x_4451_);
v___y_4452_ = _res.v0;
v___y_4453_ = _res.v1;
}
lean_dec(v___y_4452_);
v_tag_4454_ = 1;
struct lean_results_1 _res = {v_a_4450_, v_tag_4454_};
return _res;
}
v_resetjp_4460_:
{
lean_object* v___x_4463_; lean_object* v___x_4465_; 
v___x_4463_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__11, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__11_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__11);
if (v_isShared_4462_ == 0)
{
lean_ctor_set(v___x_4461_, 1, v___x_4463_);
v___x_4465_ = v___x_4461_;
goto v_reusejp_4464_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v_mctx_4456_);
lean_ctor_set(v_reuseFailAlloc_4532_, 1, v___x_4463_);
lean_ctor_set(v_reuseFailAlloc_4532_, 2, v_zetaDeltaFVarIds_4457_);
lean_ctor_set(v_reuseFailAlloc_4532_, 3, v_postponed_4458_);
lean_ctor_set(v_reuseFailAlloc_4532_, 4, v_diag_4459_);
v___x_4465_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4464_;
}
v_reusejp_4464_:
{
lean_object* v___x_4466_; lean_object* v_keyedConfig_4467_; lean_object* v_zetaDeltaSet_4468_; lean_object* v_lctx_4469_; lean_object* v_localInstances_4470_; lean_object* v_defEqCtx_x3f_4471_; lean_object* v_synthPendingDepth_4472_; lean_object* v_customCanUnfoldPredicate_x3f_4473_; uint8_t v_univApprox_4474_; uint8_t v_inTypeClassResolution_4475_; uint8_t v_cacheInferType_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v_mctx_4479_; lean_object* v_cache_4480_; lean_object* v_zetaDeltaFVarIds_4481_; lean_object* v_postponed_4482_; lean_object* v_diag_4483_; lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4531_; 
v___x_4466_ = lean_st_ref_put(v___y_4434_, v___x_4465_);
v_keyedConfig_4467_ = lean_ctor_get(v___y_4433_, 0);
v_zetaDeltaSet_4468_ = lean_ctor_get(v___y_4433_, 1);
v_lctx_4469_ = lean_ctor_get(v___y_4433_, 2);
v_localInstances_4470_ = lean_ctor_get(v___y_4433_, 3);
v_defEqCtx_x3f_4471_ = lean_ctor_get(v___y_4433_, 4);
v_synthPendingDepth_4472_ = lean_ctor_get(v___y_4433_, 5);
v_customCanUnfoldPredicate_x3f_4473_ = lean_ctor_get(v___y_4433_, 6);
v_univApprox_4474_ = lean_ctor_get_uint8(v___y_4433_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4475_ = lean_ctor_get_uint8(v___y_4433_, sizeof(void*)*7 + 2);
v_cacheInferType_4476_ = lean_ctor_get_uint8(v___y_4433_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_4473_);
lean_inc(v_synthPendingDepth_4472_);
lean_inc(v_defEqCtx_x3f_4471_);
lean_inc_ref(v_localInstances_4470_);
lean_inc_ref(v_lctx_4469_);
lean_inc(v_zetaDeltaSet_4468_);
lean_inc_ref(v_keyedConfig_4467_);
v___x_4477_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4477_, 0, v_keyedConfig_4467_);
lean_ctor_set(v___x_4477_, 1, v_zetaDeltaSet_4468_);
lean_ctor_set(v___x_4477_, 2, v_lctx_4469_);
lean_ctor_set(v___x_4477_, 3, v_localInstances_4470_);
lean_ctor_set(v___x_4477_, 4, v_defEqCtx_x3f_4471_);
lean_ctor_set(v___x_4477_, 5, v_synthPendingDepth_4472_);
lean_ctor_set(v___x_4477_, 6, v_customCanUnfoldPredicate_x3f_4473_);
lean_ctor_set_uint8(v___x_4477_, sizeof(void*)*7, v___x_4430_);
lean_ctor_set_uint8(v___x_4477_, sizeof(void*)*7 + 1, v_univApprox_4474_);
lean_ctor_set_uint8(v___x_4477_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4475_);
lean_ctor_set_uint8(v___x_4477_, sizeof(void*)*7 + 3, v_cacheInferType_4476_);
v___x_4478_ = lean_st_ref_take(v___y_4434_);
v_mctx_4479_ = lean_ctor_get(v___x_4478_, 0);
v_cache_4480_ = lean_ctor_get(v___x_4478_, 1);
v_zetaDeltaFVarIds_4481_ = lean_ctor_get(v___x_4478_, 2);
v_postponed_4482_ = lean_ctor_get(v___x_4478_, 3);
v_diag_4483_ = lean_ctor_get(v___x_4478_, 4);
v_isSharedCheck_4531_ = !lean_is_exclusive(v___x_4478_);
if (v_isSharedCheck_4531_ == 0)
{
v___x_4485_ = v___x_4478_;
v_isShared_4486_ = v_isSharedCheck_4531_;
goto v_resetjp_4484_;
}
else
{
lean_inc(v_diag_4483_);
lean_inc(v_postponed_4482_);
lean_inc(v_zetaDeltaFVarIds_4481_);
lean_inc(v_cache_4480_);
lean_inc(v_mctx_4479_);
lean_dec(v___x_4478_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4531_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v_a_4488_; lean_object* v_a_4493_; lean_object* v___y_4501_; lean_object* v___y_4505_; lean_object* v___x_4509_; 
if (v_isShared_4486_ == 0)
{
lean_ctor_set(v___x_4485_, 2, v___x_4446_);
v___x_4509_ = v___x_4485_;
goto v_reusejp_4508_;
}
else
{
lean_object* v_reuseFailAlloc_4530_; 
v_reuseFailAlloc_4530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4530_, 0, v_mctx_4479_);
lean_ctor_set(v_reuseFailAlloc_4530_, 1, v_cache_4480_);
lean_ctor_set(v_reuseFailAlloc_4530_, 2, v___x_4446_);
lean_ctor_set(v_reuseFailAlloc_4530_, 3, v_postponed_4482_);
lean_ctor_set(v_reuseFailAlloc_4530_, 4, v_diag_4483_);
v___x_4509_ = v_reuseFailAlloc_4530_;
goto v_reusejp_4508_;
}
v___jp_4487_:
{
lean_object* v___x_4489_; lean_object* v___y_4490_; uint8_t v___y_4491_; 
v___x_4489_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3(v___y_4434_, v_zetaDeltaFVarIds_4481_, v___x_4489_);
v___y_4490_ = _res.v0;
v___y_4491_ = _res.v1;
}
lean_dec(v___y_4490_);
v_a_4450_ = v_a_4488_;
goto v___jp_4449_;
}
v___jp_4492_:
{
lean_object* v___x_4494_; lean_object* v___y_4495_; uint8_t v___y_4496_; lean_object* v___y_4497_; uint8_t v___y_4498_; uint8_t v_tag_4499_; 
lean_inc(v_a_4493_);
v___x_4494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4494_, 0, v_a_4493_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__3(v___y_4434_, v_zetaDeltaFVarIds_4481_, v___x_4494_);
v___y_4495_ = _res.v0;
v___y_4496_ = _res.v1;
}
lean_dec(v___y_4495_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__2(v___y_4434_, v_cache_4448_, v___x_4494_);
v___y_4497_ = _res.v0;
v___y_4498_ = _res.v1;
}
lean_dec_ref_known(v___x_4494_, 1);
lean_dec(v___y_4497_);
v_tag_4499_ = 0;
struct lean_results_1 _res = {v_a_4493_, v_tag_4499_};
return _res;
}
v___jp_4500_:
{
if (lean_ptr_tag(v___y_4501_) == 0)
{
lean_object* v_a_4502_; 
v_a_4502_ = lean_ctor_get(v___y_4501_, 0);
lean_inc(v_a_4502_);
lean_dec_ref_known(v___y_4501_, 1);
v_a_4493_ = v_a_4502_;
goto v___jp_4492_;
}
else
{
lean_object* v_a_4503_; 
v_a_4503_ = lean_ctor_get(v___y_4501_, 0);
lean_inc(v_a_4503_);
lean_dec_ref_known(v___y_4501_, 1);
v_a_4488_ = v_a_4503_;
goto v___jp_4487_;
}
}
v___jp_4504_:
{
if (lean_ptr_tag(v___y_4505_) == 0)
{
lean_object* v_a_4506_; 
v_a_4506_ = lean_ctor_get(v___y_4505_, 0);
lean_inc(v_a_4506_);
lean_dec_ref_known(v___y_4505_, 1);
v_a_4493_ = v_a_4506_;
goto v___jp_4492_;
}
else
{
lean_object* v_a_4507_; 
v_a_4507_ = lean_ctor_get(v___y_4505_, 0);
lean_inc(v_a_4507_);
lean_dec_ref_known(v___y_4505_, 1);
v_a_4488_ = v_a_4507_;
goto v___jp_4487_;
}
}
v_reusejp_4508_:
{
lean_object* v___x_4510_; lean_object* v___x_4511_; uint8_t v_transparency_4512_; uint8_t v___x_4513_; 
v___x_4510_ = lean_st_ref_put(v___y_4434_, v___x_4509_);
v___x_4511_ = l_Lean_Meta_Context_config(v___x_4477_);
v_transparency_4512_ = lean_ctor_get_uint8(v___x_4511_, 9);
lean_dec_ref(v___x_4511_);
v___x_4513_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4512_, v___x_4441_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; uint8_t v_transparency_4517_; uint8_t v___x_4518_; uint8_t v___x_4519_; 
lean_dec_ref_known(v___x_4477_, 7);
lean_inc_ref(v_keyedConfig_4467_);
v___x_4514_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4441_, v_keyedConfig_4467_);
lean_inc(v_customCanUnfoldPredicate_x3f_4473_);
lean_inc(v_synthPendingDepth_4472_);
lean_inc(v_defEqCtx_x3f_4471_);
lean_inc_ref(v_localInstances_4470_);
lean_inc_ref(v_lctx_4469_);
lean_inc(v_zetaDeltaSet_4468_);
lean_inc_ref(v___x_4514_);
v___x_4515_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4515_, 0, v___x_4514_);
lean_ctor_set(v___x_4515_, 1, v_zetaDeltaSet_4468_);
lean_ctor_set(v___x_4515_, 2, v_lctx_4469_);
lean_ctor_set(v___x_4515_, 3, v_localInstances_4470_);
lean_ctor_set(v___x_4515_, 4, v_defEqCtx_x3f_4471_);
lean_ctor_set(v___x_4515_, 5, v_synthPendingDepth_4472_);
lean_ctor_set(v___x_4515_, 6, v_customCanUnfoldPredicate_x3f_4473_);
lean_ctor_set_uint8(v___x_4515_, sizeof(void*)*7, v___x_4430_);
lean_ctor_set_uint8(v___x_4515_, sizeof(void*)*7 + 1, v_univApprox_4474_);
lean_ctor_set_uint8(v___x_4515_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4475_);
lean_ctor_set_uint8(v___x_4515_, sizeof(void*)*7 + 3, v_cacheInferType_4476_);
v___x_4516_ = l_Lean_Meta_Context_config(v___x_4515_);
v_transparency_4517_ = lean_ctor_get_uint8(v___x_4516_, 9);
lean_dec_ref(v___x_4516_);
v___x_4518_ = 1;
v___x_4519_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_4517_, v___x_4518_);
if (v___x_4519_ == 0)
{
lean_object* v___x_4520_; 
lean_dec_ref(v___x_4514_);
lean_inc(v___y_4436_);
lean_inc_ref(v___y_4435_);
lean_inc(v___y_4434_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(v___x_4430_, v___f_4445_, v___x_4515_, v___y_4434_, v___y_4435_, v___y_4436_);
v___x_4520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4520_, 0, _res.v0);
}
v___y_4501_ = v___x_4520_;
goto v___jp_4500_;
}
else
{
lean_object* v___x_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; 
lean_dec_ref_known(v___x_4515_, 7);
v___x_4521_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4518_, v___x_4514_);
lean_inc(v_customCanUnfoldPredicate_x3f_4473_);
lean_inc(v_synthPendingDepth_4472_);
lean_inc(v_defEqCtx_x3f_4471_);
lean_inc_ref(v_localInstances_4470_);
lean_inc_ref(v_lctx_4469_);
lean_inc(v_zetaDeltaSet_4468_);
v___x_4522_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4522_, 0, v___x_4521_);
lean_ctor_set(v___x_4522_, 1, v_zetaDeltaSet_4468_);
lean_ctor_set(v___x_4522_, 2, v_lctx_4469_);
lean_ctor_set(v___x_4522_, 3, v_localInstances_4470_);
lean_ctor_set(v___x_4522_, 4, v_defEqCtx_x3f_4471_);
lean_ctor_set(v___x_4522_, 5, v_synthPendingDepth_4472_);
lean_ctor_set(v___x_4522_, 6, v_customCanUnfoldPredicate_x3f_4473_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7, v___x_4430_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7 + 1, v_univApprox_4474_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4475_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7 + 3, v_cacheInferType_4476_);
lean_inc(v___y_4436_);
lean_inc_ref(v___y_4435_);
lean_inc(v___y_4434_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(v___x_4430_, v___f_4445_, v___x_4522_, v___y_4434_, v___y_4435_, v___y_4436_);
v___x_4523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4523_, 0, _res.v0);
}
v___y_4501_ = v___x_4523_;
goto v___jp_4500_;
}
}
else
{
uint8_t v___x_4524_; uint8_t v___x_4525_; 
v___x_4524_ = 1;
v___x_4525_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_4512_, v___x_4524_);
if (v___x_4525_ == 0)
{
lean_object* v___x_4526_; 
lean_inc(v___y_4436_);
lean_inc_ref(v___y_4435_);
lean_inc(v___y_4434_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(v___x_4513_, v___f_4445_, v___x_4477_, v___y_4434_, v___y_4435_, v___y_4436_);
v___x_4526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4526_, 0, _res.v0);
}
v___y_4505_ = v___x_4526_;
goto v___jp_4504_;
}
else
{
lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; 
lean_dec_ref_known(v___x_4477_, 7);
lean_inc_ref(v_keyedConfig_4467_);
v___x_4527_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4524_, v_keyedConfig_4467_);
lean_inc(v_customCanUnfoldPredicate_x3f_4473_);
lean_inc(v_synthPendingDepth_4472_);
lean_inc(v_defEqCtx_x3f_4471_);
lean_inc_ref(v_localInstances_4470_);
lean_inc_ref(v_lctx_4469_);
lean_inc(v_zetaDeltaSet_4468_);
v___x_4528_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4528_, 0, v___x_4527_);
lean_ctor_set(v___x_4528_, 1, v_zetaDeltaSet_4468_);
lean_ctor_set(v___x_4528_, 2, v_lctx_4469_);
lean_ctor_set(v___x_4528_, 3, v_localInstances_4470_);
lean_ctor_set(v___x_4528_, 4, v_defEqCtx_x3f_4471_);
lean_ctor_set(v___x_4528_, 5, v_synthPendingDepth_4472_);
lean_ctor_set(v___x_4528_, 6, v_customCanUnfoldPredicate_x3f_4473_);
lean_ctor_set_uint8(v___x_4528_, sizeof(void*)*7, v___x_4430_);
lean_ctor_set_uint8(v___x_4528_, sizeof(void*)*7 + 1, v_univApprox_4474_);
lean_ctor_set_uint8(v___x_4528_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4475_);
lean_ctor_set_uint8(v___x_4528_, sizeof(void*)*7 + 3, v_cacheInferType_4476_);
lean_inc(v___y_4436_);
lean_inc_ref(v___y_4435_);
lean_inc(v___y_4434_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__1(v___x_4513_, v___f_4445_, v___x_4528_, v___y_4434_, v___y_4435_, v___y_4436_);
v___x_4529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4529_, 0, _res.v0);
}
v___y_4505_ = v___x_4529_;
goto v___jp_4504_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___boxed(lean_object* v___x_4535_, lean_object* v_e_4536_, lean_object* v_cls_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_){
_start:
{
uint8_t v___x_12567__boxed_4543_; lean_object* v_res_4544_; 
v___x_12567__boxed_4543_ = lean_unbox(v___x_4535_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(v___x_12567__boxed_4543_, v_e_4536_, v_cls_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_);
v_res_4544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4544_, 0, _res.v0);
}
lean_dec(v___y_4541_);
lean_dec_ref(v___y_4540_);
lean_dec(v___y_4539_);
lean_dec_ref(v___y_4538_);
return v_res_4544_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__4(lean_object* v_x_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_){
_start:
{
if (lean_ptr_tag(v_x_4545_) == 0)
{
lean_object* v_a_4551_; lean_object* v___x_4552_; uint8_t v_tag_4553_; 
v_a_4551_ = lean_ctor_get(v_x_4545_, 0);
v___x_4552_ = l_Lean_Exception_toMessageData(v_a_4551_);
v_tag_4553_ = 0;
struct lean_results_1 _res = {v___x_4552_, v_tag_4553_};
return _res;
}
else
{
lean_object* v_a_4554_; lean_object* v_snd_4555_; uint8_t v_tag_4556_; 
v_a_4554_ = lean_ctor_get(v_x_4545_, 0);
v_snd_4555_ = lean_ctor_get(v_a_4554_, 1);
v_tag_4556_ = 0;
lean_inc(v_snd_4555_);
struct lean_results_1 _res = {v_snd_4555_, v_tag_4556_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__4___boxed(lean_object* v_x_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_, lean_object* v___y_4562_){
_start:
{
lean_object* v_res_4563_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__4(v_x_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
v_res_4563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4563_, 0, _res.v0);
}
lean_dec(v___y_4561_);
lean_dec_ref(v___y_4560_);
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4558_);
lean_dec_ref(v_x_4557_);
return v_res_4563_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__7(lean_object* v_e_4564_){
_start:
{
if (lean_ptr_tag(v_e_4564_) == 0)
{
uint8_t v___x_4565_; 
v___x_4565_ = 2;
return v___x_4565_;
}
else
{
uint8_t v___x_4566_; 
v___x_4566_ = 0;
return v___x_4566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__7___boxed(lean_object* v_e_4567_){
_start:
{
uint8_t v_res_4568_; lean_object* v_r_4569_; 
v_res_4568_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__7(v_e_4567_);
lean_dec_ref(v_e_4567_);
v_r_4569_ = lean_box(v_res_4568_);
return v_r_4569_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg(lean_object* v_x_4570_){
_start:
{
if (lean_ptr_tag(v_x_4570_) == 0)
{
lean_object* v_a_4572_; uint8_t v_tag_4573_; 
v_a_4572_ = lean_ctor_get(v_x_4570_, 0);
v_tag_4573_ = 1;
lean_inc(v_a_4572_);
struct lean_results_1 _res = {v_a_4572_, v_tag_4573_};
return _res;
}
else
{
lean_object* v_a_4574_; uint8_t v_tag_4575_; 
v_a_4574_ = lean_ctor_get(v_x_4570_, 0);
v_tag_4575_ = 0;
lean_inc(v_a_4574_);
struct lean_results_1 _res = {v_a_4574_, v_tag_4575_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg___boxed(lean_object* v_x_4576_, lean_object* v___y_4577_){
_start:
{
lean_object* v_res_4578_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg(v_x_4576_);
v_res_4578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4578_, 0, _res.v0);
}
lean_dec_ref(v_x_4576_);
return v_res_4578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__5(lean_object* v_oldTraces_4579_, lean_object* v_data_4580_, lean_object* v_ref_4581_, lean_object* v_msg_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_){
_start:
{
lean_object* v_toCold_4588_; lean_object* v_currRecDepth_4589_; lean_object* v_ref_4590_; uint16_t v_optionFlags_4591_; uint8_t v_suppressElabErrors_4592_; uint8_t v_checkDeprecated_4593_; uint8_t v_isRecordingDeps_4594_; lean_object* v_ref_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v_traceState_4598_; lean_object* v_traces_4599_; lean_object* v___x_4600_; size_t v_sz_4601_; size_t v___x_4602_; lean_object* v___x_4603_; lean_object* v_msg_4604_; lean_object* v___y_4605_; uint8_t v___y_4606_; lean_object* v___x_4607_; lean_object* v_traceState_4608_; lean_object* v_env_4609_; lean_object* v_nextMacroScope_4610_; lean_object* v_ngen_4611_; lean_object* v_auxDeclNGen_4612_; lean_object* v_cache_4613_; lean_object* v_recordedDeps_4614_; lean_object* v_messages_4615_; lean_object* v_infoState_4616_; lean_object* v_snapshotTasks_4617_; lean_object* v___x_4619_; uint8_t v_isShared_4620_; uint8_t v_isSharedCheck_4638_; 
v_toCold_4588_ = lean_ctor_get(v___y_4585_, 0);
v_currRecDepth_4589_ = lean_ctor_get(v___y_4585_, 1);
v_ref_4590_ = lean_ctor_get(v___y_4585_, 2);
v_optionFlags_4591_ = lean_ctor_get_uint16(v___y_4585_, sizeof(void*)*3);
v_suppressElabErrors_4592_ = lean_ctor_get_uint8(v___y_4585_, sizeof(void*)*3 + 2);
v_checkDeprecated_4593_ = lean_ctor_get_uint8(v___y_4585_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4594_ = lean_ctor_get_uint8(v___y_4585_, sizeof(void*)*3 + 4);
v_ref_4595_ = l_Lean_replaceRef(v_ref_4581_, v_ref_4590_);
lean_inc(v_currRecDepth_4589_);
lean_inc_ref(v_toCold_4588_);
v___x_4596_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4596_, 0, v_toCold_4588_);
lean_ctor_set(v___x_4596_, 1, v_currRecDepth_4589_);
lean_ctor_set(v___x_4596_, 2, v_ref_4595_);
lean_ctor_set_uint16(v___x_4596_, sizeof(void*)*3, v_optionFlags_4591_);
lean_ctor_set_uint8(v___x_4596_, sizeof(void*)*3 + 2, v_suppressElabErrors_4592_);
lean_ctor_set_uint8(v___x_4596_, sizeof(void*)*3 + 3, v_checkDeprecated_4593_);
lean_ctor_set_uint8(v___x_4596_, sizeof(void*)*3 + 4, v_isRecordingDeps_4594_);
v___x_4597_ = lean_st_ref_get(v___y_4586_);
v_traceState_4598_ = lean_ctor_get(v___x_4597_, 4);
lean_inc_ref(v_traceState_4598_);
lean_dec(v___x_4597_);
v_traces_4599_ = lean_ctor_get(v_traceState_4598_, 0);
lean_inc_ref(v_traces_4599_);
lean_dec_ref(v_traceState_4598_);
v___x_4600_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4599_);
lean_dec_ref(v_traces_4599_);
v_sz_4601_ = lean_array_size(v___x_4600_);
v___x_4602_ = ((size_t)0ULL);
v___x_4603_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__13_spec__15(v_sz_4601_, v___x_4602_, v___x_4600_);
v_msg_4604_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4604_, 0, v_data_4580_);
lean_ctor_set(v_msg_4604_, 1, v_msg_4582_);
lean_ctor_set(v_msg_4604_, 2, v___x_4603_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_4604_, v___y_4583_, v___y_4584_, v___x_4596_, v___y_4586_);
v___y_4605_ = _res.v0;
v___y_4606_ = _res.v1;
}
lean_dec_ref_known(v___x_4596_, 3);
v___x_4607_ = lean_st_ref_take(v___y_4586_);
v_traceState_4608_ = lean_ctor_get(v___x_4607_, 4);
v_env_4609_ = lean_ctor_get(v___x_4607_, 0);
v_nextMacroScope_4610_ = lean_ctor_get(v___x_4607_, 1);
v_ngen_4611_ = lean_ctor_get(v___x_4607_, 2);
v_auxDeclNGen_4612_ = lean_ctor_get(v___x_4607_, 3);
v_cache_4613_ = lean_ctor_get(v___x_4607_, 5);
v_recordedDeps_4614_ = lean_ctor_get(v___x_4607_, 6);
v_messages_4615_ = lean_ctor_get(v___x_4607_, 7);
v_infoState_4616_ = lean_ctor_get(v___x_4607_, 8);
v_snapshotTasks_4617_ = lean_ctor_get(v___x_4607_, 9);
v_isSharedCheck_4638_ = !lean_is_exclusive(v___x_4607_);
if (v_isSharedCheck_4638_ == 0)
{
v___x_4619_ = v___x_4607_;
v_isShared_4620_ = v_isSharedCheck_4638_;
goto v_resetjp_4618_;
}
else
{
lean_inc(v_snapshotTasks_4617_);
lean_inc(v_infoState_4616_);
lean_inc(v_messages_4615_);
lean_inc(v_recordedDeps_4614_);
lean_inc(v_cache_4613_);
lean_inc(v_traceState_4608_);
lean_inc(v_auxDeclNGen_4612_);
lean_inc(v_ngen_4611_);
lean_inc(v_nextMacroScope_4610_);
lean_inc(v_env_4609_);
lean_dec(v___x_4607_);
v___x_4619_ = lean_box(0);
v_isShared_4620_ = v_isSharedCheck_4638_;
goto v_resetjp_4618_;
}
v_resetjp_4618_:
{
uint64_t v_tid_4621_; lean_object* v___x_4623_; uint8_t v_isShared_4624_; uint8_t v_isSharedCheck_4636_; 
v_tid_4621_ = lean_ctor_get_uint64(v_traceState_4608_, sizeof(void*)*1);
v_isSharedCheck_4636_ = !lean_is_exclusive(v_traceState_4608_);
if (v_isSharedCheck_4636_ == 0)
{
lean_object* v_unused_4637_; 
v_unused_4637_ = lean_ctor_get(v_traceState_4608_, 0);
lean_dec(v_unused_4637_);
v___x_4623_ = v_traceState_4608_;
v_isShared_4624_ = v_isSharedCheck_4636_;
goto v_resetjp_4622_;
}
else
{
lean_dec(v_traceState_4608_);
v___x_4623_ = lean_box(0);
v_isShared_4624_ = v_isSharedCheck_4636_;
goto v_resetjp_4622_;
}
v_resetjp_4622_:
{
lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4629_; 
v___x_4625_ = lean_box(0);
v___x_4626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4626_, 0, v_ref_4581_);
lean_ctor_set(v___x_4626_, 1, v___y_4605_);
v___x_4627_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4579_, v___x_4626_);
if (v_isShared_4624_ == 0)
{
lean_ctor_set(v___x_4623_, 0, v___x_4627_);
v___x_4629_ = v___x_4623_;
goto v_reusejp_4628_;
}
else
{
lean_object* v_reuseFailAlloc_4635_; 
v_reuseFailAlloc_4635_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4635_, 0, v___x_4627_);
lean_ctor_set_uint64(v_reuseFailAlloc_4635_, sizeof(void*)*1, v_tid_4621_);
v___x_4629_ = v_reuseFailAlloc_4635_;
goto v_reusejp_4628_;
}
v_reusejp_4628_:
{
lean_object* v___x_4631_; 
if (v_isShared_4620_ == 0)
{
lean_ctor_set(v___x_4619_, 4, v___x_4629_);
v___x_4631_ = v___x_4619_;
goto v_reusejp_4630_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v_env_4609_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_nextMacroScope_4610_);
lean_ctor_set(v_reuseFailAlloc_4634_, 2, v_ngen_4611_);
lean_ctor_set(v_reuseFailAlloc_4634_, 3, v_auxDeclNGen_4612_);
lean_ctor_set(v_reuseFailAlloc_4634_, 4, v___x_4629_);
lean_ctor_set(v_reuseFailAlloc_4634_, 5, v_cache_4613_);
lean_ctor_set(v_reuseFailAlloc_4634_, 6, v_recordedDeps_4614_);
lean_ctor_set(v_reuseFailAlloc_4634_, 7, v_messages_4615_);
lean_ctor_set(v_reuseFailAlloc_4634_, 8, v_infoState_4616_);
lean_ctor_set(v_reuseFailAlloc_4634_, 9, v_snapshotTasks_4617_);
v___x_4631_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4630_;
}
v_reusejp_4630_:
{
lean_object* v___x_4632_; uint8_t v_tag_4633_; 
v___x_4632_ = lean_st_ref_put(v___y_4586_, v___x_4631_);
v_tag_4633_ = 0;
struct lean_results_1 _res = {v___x_4625_, v_tag_4633_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__5___boxed(lean_object* v_oldTraces_4639_, lean_object* v_data_4640_, lean_object* v_ref_4641_, lean_object* v_msg_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_){
_start:
{
lean_object* v_res_4648_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__5(v_oldTraces_4639_, v_data_4640_, v_ref_4641_, v_msg_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_);
v_res_4648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4648_, 0, _res.v0);
}
lean_dec(v___y_4646_);
lean_dec_ref(v___y_4645_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
return v_res_4648_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4(lean_object* v_cls_4649_, uint8_t v_collapsed_4650_, lean_object* v_tag_4651_, lean_object* v_opts_4652_, uint8_t v_clsEnabled_4653_, lean_object* v_oldTraces_4654_, lean_object* v_msg_4655_, lean_object* v_resStartStop_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_){
_start:
{
lean_object* v_fst_4662_; lean_object* v_snd_4663_; lean_object* v___y_4665_; lean_object* v___y_4666_; lean_object* v_data_4667_; lean_object* v_fst_4673_; lean_object* v_snd_4674_; lean_object* v___x_4675_; uint8_t v___x_4676_; lean_object* v___y_4678_; lean_object* v_a_4679_; uint8_t v___y_4694_; double v___y_4727_; 
v_fst_4662_ = lean_ctor_get(v_resStartStop_4656_, 0);
lean_inc(v_fst_4662_);
v_snd_4663_ = lean_ctor_get(v_resStartStop_4656_, 1);
lean_inc(v_snd_4663_);
lean_dec_ref(v_resStartStop_4656_);
v_fst_4673_ = lean_ctor_get(v_snd_4663_, 0);
lean_inc(v_fst_4673_);
v_snd_4674_ = lean_ctor_get(v_snd_4663_, 1);
lean_inc(v_snd_4674_);
lean_dec(v_snd_4663_);
v___x_4675_ = l_Lean_trace_profiler;
v___x_4676_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_opts_4652_, v___x_4675_);
if (v___x_4676_ == 0)
{
v___y_4694_ = v___x_4676_;
goto v___jp_4693_;
}
else
{
lean_object* v___x_4732_; uint8_t v___x_4733_; 
v___x_4732_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4733_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_opts_4652_, v___x_4732_);
if (v___x_4733_ == 0)
{
lean_object* v___x_4734_; lean_object* v___x_4735_; double v___x_4736_; double v___x_4737_; double v___x_4738_; 
v___x_4734_ = l_Lean_trace_profiler_threshold;
v___x_4735_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(v_opts_4652_, v___x_4734_);
v___x_4736_ = lean_float_of_nat(v___x_4735_);
lean_dec(v___x_4735_);
v___x_4737_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4738_ = lean_float_div(v___x_4736_, v___x_4737_);
v___y_4727_ = v___x_4738_;
goto v___jp_4726_;
}
else
{
lean_object* v___x_4739_; lean_object* v___x_4740_; double v___x_4741_; 
v___x_4739_ = l_Lean_trace_profiler_threshold;
v___x_4740_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6_spec__16(v_opts_4652_, v___x_4739_);
v___x_4741_ = lean_float_of_nat(v___x_4740_);
lean_dec(v___x_4740_);
v___y_4727_ = v___x_4741_;
goto v___jp_4726_;
}
}
v___jp_4664_:
{
lean_object* v___y_4668_; uint8_t v___y_4669_; 
lean_inc(v___y_4665_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__5(v_oldTraces_4654_, v_data_4667_, v___y_4665_, v___y_4666_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_);
v___y_4668_ = _res.v0;
v___y_4669_ = _res.v1;
}
if (v___y_4669_ == 0)
{
lean_object* v___y_4670_; uint8_t v___y_4671_; 
lean_dec(v___y_4668_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg(v_fst_4662_);
v___y_4670_ = _res.v0;
v___y_4671_ = _res.v1;
}
lean_dec(v_fst_4662_);
struct lean_results_1 _res = {v___y_4670_, v___y_4671_};
return _res;
}
else
{
uint8_t v_tag_4672_; 
lean_dec(v_fst_4662_);
v_tag_4672_ = 1;
struct lean_results_1 _res = {v___y_4668_, v_tag_4672_};
return _res;
}
}
v___jp_4677_:
{
uint8_t v_result_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; double v___x_4683_; lean_object* v_data_4684_; 
v_result_4680_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__7(v_fst_4662_);
v___x_4681_ = lean_box(v_result_4680_);
v___x_4682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4682_, 0, v___x_4681_);
v___x_4683_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4651_);
lean_inc_ref(v___x_4682_);
lean_inc(v_cls_4649_);
v_data_4684_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4684_, 0, v_cls_4649_);
lean_ctor_set(v_data_4684_, 1, v___x_4682_);
lean_ctor_set(v_data_4684_, 2, v_tag_4651_);
lean_ctor_set_float(v_data_4684_, sizeof(void*)*3, v___x_4683_);
lean_ctor_set_float(v_data_4684_, sizeof(void*)*3 + 8, v___x_4683_);
lean_ctor_set_uint8(v_data_4684_, sizeof(void*)*3 + 16, v_collapsed_4650_);
if (v___x_4676_ == 0)
{
lean_dec_ref_known(v___x_4682_, 1);
lean_dec(v_snd_4674_);
lean_dec(v_fst_4673_);
lean_dec_ref(v_tag_4651_);
lean_dec(v_cls_4649_);
v___y_4665_ = v___y_4678_;
v___y_4666_ = v_a_4679_;
v_data_4667_ = v_data_4684_;
goto v___jp_4664_;
}
else
{
lean_object* v_data_4685_; double v___x_4686_; double v___x_4687_; 
lean_dec_ref_known(v_data_4684_, 3);
v_data_4685_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4685_, 0, v_cls_4649_);
lean_ctor_set(v_data_4685_, 1, v___x_4682_);
lean_ctor_set(v_data_4685_, 2, v_tag_4651_);
v___x_4686_ = lean_unbox_float(v_fst_4673_);
lean_dec(v_fst_4673_);
lean_ctor_set_float(v_data_4685_, sizeof(void*)*3, v___x_4686_);
v___x_4687_ = lean_unbox_float(v_snd_4674_);
lean_dec(v_snd_4674_);
lean_ctor_set_float(v_data_4685_, sizeof(void*)*3 + 8, v___x_4687_);
lean_ctor_set_uint8(v_data_4685_, sizeof(void*)*3 + 16, v_collapsed_4650_);
v___y_4665_ = v___y_4678_;
v___y_4666_ = v_a_4679_;
v_data_4667_ = v_data_4685_;
goto v___jp_4664_;
}
}
v___jp_4688_:
{
lean_object* v_ref_4689_; lean_object* v___x_4690_; 
v_ref_4689_ = lean_ctor_get(v___y_4659_, 2);
lean_inc(v___y_4660_);
lean_inc_ref(v___y_4659_);
lean_inc(v___y_4658_);
lean_inc_ref(v___y_4657_);
lean_inc(v_fst_4662_);
v___x_4690_ = lean_apply_6(v_msg_4655_, v_fst_4662_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, lean_box(0));
if (lean_ptr_tag(v___x_4690_) == 0)
{
lean_object* v_a_4691_; 
v_a_4691_ = lean_ctor_get(v___x_4690_, 0);
lean_inc(v_a_4691_);
lean_dec_ref_known(v___x_4690_, 1);
v___y_4678_ = v_ref_4689_;
v_a_4679_ = v_a_4691_;
goto v___jp_4677_;
}
else
{
lean_object* v___x_4692_; 
lean_dec_ref_known(v___x_4690_, 1);
v___x_4692_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__6___closed__1);
v___y_4678_ = v_ref_4689_;
v_a_4679_ = v___x_4692_;
goto v___jp_4677_;
}
}
v___jp_4693_:
{
if (v_clsEnabled_4653_ == 0)
{
if (v___y_4694_ == 0)
{
lean_object* v___x_4695_; lean_object* v_traceState_4696_; lean_object* v_env_4697_; lean_object* v_nextMacroScope_4698_; lean_object* v_ngen_4699_; lean_object* v_auxDeclNGen_4700_; lean_object* v_cache_4701_; lean_object* v_recordedDeps_4702_; lean_object* v_messages_4703_; lean_object* v_infoState_4704_; lean_object* v_snapshotTasks_4705_; lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4725_; 
lean_dec(v_snd_4674_);
lean_dec(v_fst_4673_);
lean_dec_ref(v_msg_4655_);
lean_dec_ref(v_tag_4651_);
lean_dec(v_cls_4649_);
v___x_4695_ = lean_st_ref_take(v___y_4660_);
v_traceState_4696_ = lean_ctor_get(v___x_4695_, 4);
v_env_4697_ = lean_ctor_get(v___x_4695_, 0);
v_nextMacroScope_4698_ = lean_ctor_get(v___x_4695_, 1);
v_ngen_4699_ = lean_ctor_get(v___x_4695_, 2);
v_auxDeclNGen_4700_ = lean_ctor_get(v___x_4695_, 3);
v_cache_4701_ = lean_ctor_get(v___x_4695_, 5);
v_recordedDeps_4702_ = lean_ctor_get(v___x_4695_, 6);
v_messages_4703_ = lean_ctor_get(v___x_4695_, 7);
v_infoState_4704_ = lean_ctor_get(v___x_4695_, 8);
v_snapshotTasks_4705_ = lean_ctor_get(v___x_4695_, 9);
v_isSharedCheck_4725_ = !lean_is_exclusive(v___x_4695_);
if (v_isSharedCheck_4725_ == 0)
{
v___x_4707_ = v___x_4695_;
v_isShared_4708_ = v_isSharedCheck_4725_;
goto v_resetjp_4706_;
}
else
{
lean_inc(v_snapshotTasks_4705_);
lean_inc(v_infoState_4704_);
lean_inc(v_messages_4703_);
lean_inc(v_recordedDeps_4702_);
lean_inc(v_cache_4701_);
lean_inc(v_traceState_4696_);
lean_inc(v_auxDeclNGen_4700_);
lean_inc(v_ngen_4699_);
lean_inc(v_nextMacroScope_4698_);
lean_inc(v_env_4697_);
lean_dec(v___x_4695_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4725_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
uint64_t v_tid_4709_; lean_object* v_traces_4710_; lean_object* v___x_4712_; uint8_t v_isShared_4713_; uint8_t v_isSharedCheck_4724_; 
v_tid_4709_ = lean_ctor_get_uint64(v_traceState_4696_, sizeof(void*)*1);
v_traces_4710_ = lean_ctor_get(v_traceState_4696_, 0);
v_isSharedCheck_4724_ = !lean_is_exclusive(v_traceState_4696_);
if (v_isSharedCheck_4724_ == 0)
{
v___x_4712_ = v_traceState_4696_;
v_isShared_4713_ = v_isSharedCheck_4724_;
goto v_resetjp_4711_;
}
else
{
lean_inc(v_traces_4710_);
lean_dec(v_traceState_4696_);
v___x_4712_ = lean_box(0);
v_isShared_4713_ = v_isSharedCheck_4724_;
goto v_resetjp_4711_;
}
v_resetjp_4711_:
{
lean_object* v___x_4714_; lean_object* v___x_4716_; 
v___x_4714_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4654_, v_traces_4710_);
lean_dec_ref(v_traces_4710_);
if (v_isShared_4713_ == 0)
{
lean_ctor_set(v___x_4712_, 0, v___x_4714_);
v___x_4716_ = v___x_4712_;
goto v_reusejp_4715_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4714_);
lean_ctor_set_uint64(v_reuseFailAlloc_4723_, sizeof(void*)*1, v_tid_4709_);
v___x_4716_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4715_;
}
v_reusejp_4715_:
{
lean_object* v___x_4718_; 
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 4, v___x_4716_);
v___x_4718_ = v___x_4707_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v_env_4697_);
lean_ctor_set(v_reuseFailAlloc_4722_, 1, v_nextMacroScope_4698_);
lean_ctor_set(v_reuseFailAlloc_4722_, 2, v_ngen_4699_);
lean_ctor_set(v_reuseFailAlloc_4722_, 3, v_auxDeclNGen_4700_);
lean_ctor_set(v_reuseFailAlloc_4722_, 4, v___x_4716_);
lean_ctor_set(v_reuseFailAlloc_4722_, 5, v_cache_4701_);
lean_ctor_set(v_reuseFailAlloc_4722_, 6, v_recordedDeps_4702_);
lean_ctor_set(v_reuseFailAlloc_4722_, 7, v_messages_4703_);
lean_ctor_set(v_reuseFailAlloc_4722_, 8, v_infoState_4704_);
lean_ctor_set(v_reuseFailAlloc_4722_, 9, v_snapshotTasks_4705_);
v___x_4718_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
lean_object* v___x_4719_; lean_object* v___y_4720_; uint8_t v___y_4721_; 
v___x_4719_ = lean_st_ref_put(v___y_4660_, v___x_4718_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg(v_fst_4662_);
v___y_4720_ = _res.v0;
v___y_4721_ = _res.v1;
}
lean_dec(v_fst_4662_);
struct lean_results_1 _res = {v___y_4720_, v___y_4721_};
return _res;
}
}
}
}
}
else
{
goto v___jp_4688_;
}
}
else
{
goto v___jp_4688_;
}
}
v___jp_4726_:
{
double v___x_4728_; double v___x_4729_; double v___x_4730_; uint8_t v___x_4731_; 
v___x_4728_ = lean_unbox_float(v_snd_4674_);
v___x_4729_ = lean_unbox_float(v_fst_4673_);
v___x_4730_ = lean_float_sub(v___x_4728_, v___x_4729_);
v___x_4731_ = lean_float_decLt(v___y_4727_, v___x_4730_);
v___y_4694_ = v___x_4731_;
goto v___jp_4693_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4___boxed(lean_object* v_cls_4742_, lean_object* v_collapsed_4743_, lean_object* v_tag_4744_, lean_object* v_opts_4745_, lean_object* v_clsEnabled_4746_, lean_object* v_oldTraces_4747_, lean_object* v_msg_4748_, lean_object* v_resStartStop_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_){
_start:
{
uint8_t v_collapsed_boxed_4755_; uint8_t v_clsEnabled_boxed_4756_; lean_object* v_res_4757_; 
v_collapsed_boxed_4755_ = lean_unbox(v_collapsed_4743_);
v_clsEnabled_boxed_4756_ = lean_unbox(v_clsEnabled_4746_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4(v_cls_4742_, v_collapsed_boxed_4755_, v_tag_4744_, v_opts_4745_, v_clsEnabled_boxed_4756_, v_oldTraces_4747_, v_msg_4748_, v_resStartStop_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_);
v_res_4757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4757_, 0, _res.v0);
}
lean_dec(v___y_4753_);
lean_dec_ref(v___y_4752_);
lean_dec(v___y_4751_);
lean_dec_ref(v___y_4750_);
lean_dec_ref(v_opts_4745_);
return v_res_4757_;
}
}
static lean_object* _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__2(void){
_start:
{
lean_object* v_cls_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; 
v_cls_4762_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0));
v___x_4763_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__5));
v___x_4764_ = l_Lean_Name_append(v___x_4763_, v_cls_4762_);
return v___x_4764_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main(lean_object* v_e_4765_, lean_object* v_a_4766_, lean_object* v_a_4767_, lean_object* v_a_4768_, lean_object* v_a_4769_){
_start:
{
lean_object* v___y_4772_; lean_object* v_toCold_4778_; lean_object* v_options_4779_; lean_object* v_inheritedTraceOptions_4780_; uint8_t v_hasTrace_4781_; lean_object* v_cls_4782_; uint8_t v___x_4783_; 
v_toCold_4778_ = lean_ctor_get(v_a_4768_, 0);
v_options_4779_ = lean_ctor_get(v_toCold_4778_, 2);
v_inheritedTraceOptions_4780_ = lean_ctor_get(v_toCold_4778_, 11);
v_hasTrace_4781_ = lean_ctor_get_uint8(v_options_4779_, sizeof(void*)*1);
v_cls_4782_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0));
v___x_4783_ = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_hasDepLet(v_e_4765_);
if (v_hasTrace_4781_ == 0)
{
lean_object* v___x_4784_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(v___x_4783_, v_e_4765_, v_cls_4782_, v_a_4766_, v_a_4767_, v_a_4768_, v_a_4769_);
v___x_4784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4784_, 0, _res.v0);
}
v___y_4772_ = v___x_4784_;
goto v___jp_4771_;
}
else
{
lean_object* v___f_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; lean_object* v___y_4790_; lean_object* v___y_4791_; lean_object* v_a_4792_; lean_object* v___y_4805_; lean_object* v___y_4806_; lean_object* v_a_4807_; 
v___f_4785_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__1));
v___x_4786_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize_spec__2___redArg___closed__0));
v___x_4787_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__2, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__2_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__2);
v___x_4788_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4780_, v_options_4779_, v___x_4787_);
if (v___x_4788_ == 0)
{
lean_object* v___x_4831_; uint8_t v___x_4832_; 
v___x_4831_ = l_Lean_trace_profiler;
v___x_4832_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_options_4779_, v___x_4831_);
if (v___x_4832_ == 0)
{
lean_object* v___x_4833_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(v___x_4783_, v_e_4765_, v_cls_4782_, v_a_4766_, v_a_4767_, v_a_4768_, v_a_4769_);
v___x_4833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4833_, 0, _res.v0);
}
v___y_4772_ = v___x_4833_;
goto v___jp_4771_;
}
else
{
goto v___jp_4816_;
}
}
else
{
goto v___jp_4816_;
}
v___jp_4789_:
{
lean_object* v___x_4793_; double v___x_4794_; double v___x_4795_; double v___x_4796_; double v___x_4797_; double v___x_4798_; lean_object* v___x_4799_; lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4803_; 
v___x_4793_ = lean_io_mono_nanos_now();
v___x_4794_ = lean_float_of_nat(v___y_4791_);
lean_dec(v___y_4791_);
v___x_4795_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4796_ = lean_float_div(v___x_4794_, v___x_4795_);
v___x_4797_ = lean_float_of_nat(v___x_4793_);
lean_dec(v___x_4793_);
v___x_4798_ = lean_float_div(v___x_4797_, v___x_4795_);
v___x_4799_ = lean_box_float(v___x_4796_);
v___x_4800_ = lean_box_float(v___x_4798_);
v___x_4801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4801_, 0, v___x_4799_);
lean_ctor_set(v___x_4801_, 1, v___x_4800_);
v___x_4802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4802_, 0, v_a_4792_);
lean_ctor_set(v___x_4802_, 1, v___x_4801_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4(v_cls_4782_, v_hasTrace_4781_, v___x_4786_, v_options_4779_, v___x_4788_, v___y_4790_, v___f_4785_, v___x_4802_, v_a_4766_, v_a_4767_, v_a_4768_, v_a_4769_);
v___x_4803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4803_, 0, _res.v0);
}
v___y_4772_ = v___x_4803_;
goto v___jp_4771_;
}
v___jp_4804_:
{
lean_object* v___x_4808_; double v___x_4809_; double v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; 
v___x_4808_ = lean_io_get_num_heartbeats();
v___x_4809_ = lean_float_of_nat(v___y_4806_);
lean_dec(v___y_4806_);
v___x_4810_ = lean_float_of_nat(v___x_4808_);
lean_dec(v___x_4808_);
v___x_4811_ = lean_box_float(v___x_4809_);
v___x_4812_ = lean_box_float(v___x_4810_);
v___x_4813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4813_, 0, v___x_4811_);
lean_ctor_set(v___x_4813_, 1, v___x_4812_);
v___x_4814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4814_, 0, v_a_4807_);
lean_ctor_set(v___x_4814_, 1, v___x_4813_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4(v_cls_4782_, v_hasTrace_4781_, v___x_4786_, v_options_4779_, v___x_4788_, v___y_4805_, v___f_4785_, v___x_4814_, v_a_4766_, v_a_4767_, v_a_4768_, v_a_4769_);
v___x_4815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4815_, 0, _res.v0);
}
v___y_4772_ = v___x_4815_;
goto v___jp_4771_;
}
v___jp_4816_:
{
lean_object* v___y_4817_; uint8_t v___y_4818_; lean_object* v___x_4819_; uint8_t v___x_4820_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__3___redArg(v_a_4769_);
v___y_4817_ = _res.v0;
v___y_4818_ = _res.v1;
}
v___x_4819_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4820_ = l_Lean_Option_get___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visit_spec__5(v_options_4779_, v___x_4819_);
if (v___x_4820_ == 0)
{
lean_object* v___x_4821_; lean_object* v___y_4822_; uint8_t v___y_4823_; 
v___x_4821_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(v___x_4783_, v_e_4765_, v_cls_4782_, v_a_4766_, v_a_4767_, v_a_4768_, v_a_4769_);
v___y_4822_ = _res.v0;
v___y_4823_ = _res.v1;
}
if (v___y_4823_ == 0)
{
lean_object* v___x_4824_; 
v___x_4824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4824_, 0, v___y_4822_);
v___y_4790_ = v___y_4817_;
v___y_4791_ = v___x_4821_;
v_a_4792_ = v___x_4824_;
goto v___jp_4789_;
}
else
{
lean_object* v___x_4825_; 
v___x_4825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4825_, 0, v___y_4822_);
v___y_4790_ = v___y_4817_;
v___y_4791_ = v___x_4821_;
v_a_4792_ = v___x_4825_;
goto v___jp_4789_;
}
}
else
{
lean_object* v___x_4826_; lean_object* v___y_4827_; uint8_t v___y_4828_; 
v___x_4826_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5(v___x_4783_, v_e_4765_, v_cls_4782_, v_a_4766_, v_a_4767_, v_a_4768_, v_a_4769_);
v___y_4827_ = _res.v0;
v___y_4828_ = _res.v1;
}
if (v___y_4828_ == 0)
{
lean_object* v___x_4829_; 
v___x_4829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4829_, 0, v___y_4827_);
v___y_4805_ = v___y_4817_;
v___y_4806_ = v___x_4826_;
v_a_4807_ = v___x_4829_;
goto v___jp_4804_;
}
else
{
lean_object* v___x_4830_; 
v___x_4830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4830_, 0, v___y_4827_);
v___y_4805_ = v___y_4817_;
v___y_4806_ = v___x_4826_;
v_a_4807_ = v___x_4830_;
goto v___jp_4804_;
}
}
}
}
v___jp_4771_:
{
if (lean_ptr_tag(v___y_4772_) == 0)
{
lean_object* v_a_4773_; lean_object* v_fst_4774_; uint8_t v_tag_4775_; 
v_a_4773_ = lean_ctor_get(v___y_4772_, 0);
lean_inc(v_a_4773_);
lean_dec_ref_known(v___y_4772_, 1);
v_fst_4774_ = lean_ctor_get(v_a_4773_, 0);
lean_inc(v_fst_4774_);
lean_dec(v_a_4773_);
v_tag_4775_ = 0;
struct lean_results_1 _res = {v_fst_4774_, v_tag_4775_};
return _res;
}
else
{
lean_object* v_a_4776_; uint8_t v_tag_4777_; 
v_a_4776_ = lean_ctor_get(v___y_4772_, 0);
lean_inc(v_a_4776_);
lean_dec_ref_known(v___y_4772_, 1);
v_tag_4777_ = 1;
struct lean_results_1 _res = {v_a_4776_, v_tag_4777_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___boxed(lean_object* v_e_4834_, lean_object* v_a_4835_, lean_object* v_a_4836_, lean_object* v_a_4837_, lean_object* v_a_4838_, lean_object* v_a_4839_){
_start:
{
lean_object* v_res_4840_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main(v_e_4834_, v_a_4835_, v_a_4836_, v_a_4837_, v_a_4838_);
v_res_4840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4840_, 0, _res.v0);
}
lean_dec(v_a_4838_);
lean_dec_ref(v_a_4837_);
lean_dec(v_a_4836_);
lean_dec_ref(v_a_4835_);
return v_res_4840_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1_spec__1(lean_object* v_00_u03b2_4841_){
_start:
{
lean_object* v___x_4842_; 
v___x_4842_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6);
return v___x_4842_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1___redArg(){
_start:
{
lean_object* v___x_4844_; 
v___x_4844_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6);
return v___x_4844_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1___redArg___boxed(lean_object* v___dummy_4845_){
_start:
{
lean_object* v_res_4846_; 
v_res_4846_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1___redArg();
return v_res_4846_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__1(lean_object* v_00_u03b2_4847_){
_start:
{
lean_object* v___x_4848_; 
v___x_4848_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6);
return v___x_4848_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6(lean_object* v_00_u03b1_4849_, lean_object* v_x_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___redArg(v_x_4850_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6___boxed(lean_object* v_00_u03b1_4858_, lean_object* v_x_4859_, lean_object* v___y_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_){
_start:
{
lean_object* v_res_4865_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__4_spec__6(v_00_u03b1_4858_, v_x_4859_, v___y_4860_, v___y_4861_, v___y_4862_, v___y_4863_);
v_res_4865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4865_, 0, _res.v0);
}
lean_dec(v___y_4863_);
lean_dec_ref(v___y_4862_);
lean_dec(v___y_4861_);
lean_dec_ref(v___y_4860_);
lean_dec_ref(v_x_4859_);
return v_res_4865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg(lean_object* v_e_4866_, lean_object* v___y_4867_){
_start:
{
uint8_t v___x_4869_; 
v___x_4869_ = l_Lean_Expr_hasMVar(v_e_4866_);
if (v___x_4869_ == 0)
{
uint8_t v_tag_4870_; 
v_tag_4870_ = 0;
struct lean_results_1 _res = {v_e_4866_, v_tag_4870_};
return _res;
}
else
{
lean_object* v___x_4871_; lean_object* v_mctx_4872_; lean_object* v___x_4873_; lean_object* v_fst_4874_; lean_object* v_snd_4875_; lean_object* v___x_4876_; lean_object* v_cache_4877_; lean_object* v_zetaDeltaFVarIds_4878_; lean_object* v_postponed_4879_; lean_object* v_diag_4880_; lean_object* v___x_4882_; uint8_t v_isShared_4883_; uint8_t v_isSharedCheck_4889_; 
v___x_4871_ = lean_st_ref_get(v___y_4867_);
v_mctx_4872_ = lean_ctor_get(v___x_4871_, 0);
lean_inc_ref(v_mctx_4872_);
lean_dec(v___x_4871_);
v___x_4873_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_4866_, v_mctx_4872_);
v_fst_4874_ = lean_ctor_get(v___x_4873_, 0);
lean_inc(v_fst_4874_);
v_snd_4875_ = lean_ctor_get(v___x_4873_, 1);
lean_inc(v_snd_4875_);
lean_dec_ref(v___x_4873_);
v___x_4876_ = lean_st_ref_take(v___y_4867_);
v_cache_4877_ = lean_ctor_get(v___x_4876_, 1);
v_zetaDeltaFVarIds_4878_ = lean_ctor_get(v___x_4876_, 2);
v_postponed_4879_ = lean_ctor_get(v___x_4876_, 3);
v_diag_4880_ = lean_ctor_get(v___x_4876_, 4);
v_isSharedCheck_4889_ = !lean_is_exclusive(v___x_4876_);
if (v_isSharedCheck_4889_ == 0)
{
lean_object* v_unused_4890_; 
v_unused_4890_ = lean_ctor_get(v___x_4876_, 0);
lean_dec(v_unused_4890_);
v___x_4882_ = v___x_4876_;
v_isShared_4883_ = v_isSharedCheck_4889_;
goto v_resetjp_4881_;
}
else
{
lean_inc(v_diag_4880_);
lean_inc(v_postponed_4879_);
lean_inc(v_zetaDeltaFVarIds_4878_);
lean_inc(v_cache_4877_);
lean_dec(v___x_4876_);
v___x_4882_ = lean_box(0);
v_isShared_4883_ = v_isSharedCheck_4889_;
goto v_resetjp_4881_;
}
v_resetjp_4881_:
{
lean_object* v___x_4885_; 
if (v_isShared_4883_ == 0)
{
lean_ctor_set(v___x_4882_, 0, v_snd_4875_);
v___x_4885_ = v___x_4882_;
goto v_reusejp_4884_;
}
else
{
lean_object* v_reuseFailAlloc_4888_; 
v_reuseFailAlloc_4888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4888_, 0, v_snd_4875_);
lean_ctor_set(v_reuseFailAlloc_4888_, 1, v_cache_4877_);
lean_ctor_set(v_reuseFailAlloc_4888_, 2, v_zetaDeltaFVarIds_4878_);
lean_ctor_set(v_reuseFailAlloc_4888_, 3, v_postponed_4879_);
lean_ctor_set(v_reuseFailAlloc_4888_, 4, v_diag_4880_);
v___x_4885_ = v_reuseFailAlloc_4888_;
goto v_reusejp_4884_;
}
v_reusejp_4884_:
{
lean_object* v___x_4886_; uint8_t v_tag_4887_; 
v___x_4886_ = lean_st_ref_put(v___y_4867_, v___x_4885_);
v_tag_4887_ = 0;
struct lean_results_1 _res = {v_fst_4874_, v_tag_4887_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg___boxed(lean_object* v_e_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_){
_start:
{
lean_object* v_res_4894_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg(v_e_4891_, v___y_4892_);
v_res_4894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4894_, 0, _res.v0);
}
lean_dec(v___y_4892_);
return v_res_4894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0(lean_object* v_e_4895_, lean_object* v___y_4896_, lean_object* v___y_4897_, lean_object* v___y_4898_, lean_object* v___y_4899_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg(v_e_4895_, v___y_4897_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___boxed(lean_object* v_e_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_){
_start:
{
lean_object* v_res_4909_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0(v_e_4903_, v___y_4904_, v___y_4905_, v___y_4906_, v___y_4907_);
v_res_4909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4909_, 0, _res.v0);
}
lean_dec(v___y_4907_);
lean_dec_ref(v___y_4906_);
lean_dec(v___y_4905_);
lean_dec_ref(v___y_4904_);
return v_res_4909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg(lean_object* v_category_4910_, lean_object* v_opts_4911_, lean_object* v_act_4912_, lean_object* v_decl_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_){
_start:
{
lean_object* v___x_4919_; 
lean_inc(v___y_4917_);
lean_inc_ref(v___y_4916_);
lean_inc(v___y_4915_);
lean_inc_ref(v___y_4914_);
v___x_4919_ = lean_apply_4(v_act_4912_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_);
return l_Lean_profileitIOUnsafe___redArg(v_category_4910_, v_opts_4911_, v___x_4919_, v_decl_4913_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg___boxed(lean_object* v_category_4922_, lean_object* v_opts_4923_, lean_object* v_act_4924_, lean_object* v_decl_4925_, lean_object* v___y_4926_, lean_object* v___y_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_, lean_object* v___y_4930_){
_start:
{
lean_object* v_res_4931_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg(v_category_4922_, v_opts_4923_, v_act_4924_, v_decl_4925_, v___y_4926_, v___y_4927_, v___y_4928_, v___y_4929_);
v_res_4931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4931_, 0, _res.v0);
}
lean_dec(v___y_4929_);
lean_dec_ref(v___y_4928_);
lean_dec(v___y_4927_);
lean_dec_ref(v___y_4926_);
lean_dec_ref(v_opts_4923_);
lean_dec_ref(v_category_4922_);
return v_res_4931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2(lean_object* v_00_u03b1_4932_, lean_object* v_category_4933_, lean_object* v_opts_4934_, lean_object* v_act_4935_, lean_object* v_decl_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_){
_start:
{
return l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg(v_category_4933_, v_opts_4934_, v_act_4935_, v_decl_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___boxed(lean_object* v_00_u03b1_4944_, lean_object* v_category_4945_, lean_object* v_opts_4946_, lean_object* v_act_4947_, lean_object* v_decl_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_, lean_object* v___y_4951_, lean_object* v___y_4952_, lean_object* v___y_4953_){
_start:
{
lean_object* v_res_4954_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2(v_00_u03b1_4944_, v_category_4945_, v_opts_4946_, v_act_4947_, v_decl_4948_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_);
v_res_4954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4954_, 0, _res.v0);
}
lean_dec(v___y_4952_);
lean_dec_ref(v___y_4951_);
lean_dec(v___y_4950_);
lean_dec_ref(v___y_4949_);
lean_dec_ref(v_opts_4946_);
lean_dec_ref(v_category_4945_);
return v_res_4954_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0(lean_object* v___y_4955_, uint8_t v_isExporting_4956_, lean_object* v___x_4957_, lean_object* v___y_4958_, lean_object* v___x_4959_, lean_object* v_a_x3f_4960_){
_start:
{
lean_object* v___x_4962_; lean_object* v_env_4963_; lean_object* v_nextMacroScope_4964_; lean_object* v_ngen_4965_; lean_object* v_auxDeclNGen_4966_; lean_object* v_traceState_4967_; lean_object* v_recordedDeps_4968_; lean_object* v_messages_4969_; lean_object* v_infoState_4970_; lean_object* v_snapshotTasks_4971_; lean_object* v___x_4973_; uint8_t v_isShared_4974_; uint8_t v_isSharedCheck_4996_; 
v___x_4962_ = lean_st_ref_take(v___y_4955_);
v_env_4963_ = lean_ctor_get(v___x_4962_, 0);
v_nextMacroScope_4964_ = lean_ctor_get(v___x_4962_, 1);
v_ngen_4965_ = lean_ctor_get(v___x_4962_, 2);
v_auxDeclNGen_4966_ = lean_ctor_get(v___x_4962_, 3);
v_traceState_4967_ = lean_ctor_get(v___x_4962_, 4);
v_recordedDeps_4968_ = lean_ctor_get(v___x_4962_, 6);
v_messages_4969_ = lean_ctor_get(v___x_4962_, 7);
v_infoState_4970_ = lean_ctor_get(v___x_4962_, 8);
v_snapshotTasks_4971_ = lean_ctor_get(v___x_4962_, 9);
v_isSharedCheck_4996_ = !lean_is_exclusive(v___x_4962_);
if (v_isSharedCheck_4996_ == 0)
{
lean_object* v_unused_4997_; 
v_unused_4997_ = lean_ctor_get(v___x_4962_, 5);
lean_dec(v_unused_4997_);
v___x_4973_ = v___x_4962_;
v_isShared_4974_ = v_isSharedCheck_4996_;
goto v_resetjp_4972_;
}
else
{
lean_inc(v_snapshotTasks_4971_);
lean_inc(v_infoState_4970_);
lean_inc(v_messages_4969_);
lean_inc(v_recordedDeps_4968_);
lean_inc(v_traceState_4967_);
lean_inc(v_auxDeclNGen_4966_);
lean_inc(v_ngen_4965_);
lean_inc(v_nextMacroScope_4964_);
lean_inc(v_env_4963_);
lean_dec(v___x_4962_);
v___x_4973_ = lean_box(0);
v_isShared_4974_ = v_isSharedCheck_4996_;
goto v_resetjp_4972_;
}
v_resetjp_4972_:
{
lean_object* v___x_4975_; lean_object* v___x_4977_; 
v___x_4975_ = l_Lean_Environment_setExporting(v_env_4963_, v_isExporting_4956_);
if (v_isShared_4974_ == 0)
{
lean_ctor_set(v___x_4973_, 5, v___x_4957_);
lean_ctor_set(v___x_4973_, 0, v___x_4975_);
v___x_4977_ = v___x_4973_;
goto v_reusejp_4976_;
}
else
{
lean_object* v_reuseFailAlloc_4995_; 
v_reuseFailAlloc_4995_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4995_, 0, v___x_4975_);
lean_ctor_set(v_reuseFailAlloc_4995_, 1, v_nextMacroScope_4964_);
lean_ctor_set(v_reuseFailAlloc_4995_, 2, v_ngen_4965_);
lean_ctor_set(v_reuseFailAlloc_4995_, 3, v_auxDeclNGen_4966_);
lean_ctor_set(v_reuseFailAlloc_4995_, 4, v_traceState_4967_);
lean_ctor_set(v_reuseFailAlloc_4995_, 5, v___x_4957_);
lean_ctor_set(v_reuseFailAlloc_4995_, 6, v_recordedDeps_4968_);
lean_ctor_set(v_reuseFailAlloc_4995_, 7, v_messages_4969_);
lean_ctor_set(v_reuseFailAlloc_4995_, 8, v_infoState_4970_);
lean_ctor_set(v_reuseFailAlloc_4995_, 9, v_snapshotTasks_4971_);
v___x_4977_ = v_reuseFailAlloc_4995_;
goto v_reusejp_4976_;
}
v_reusejp_4976_:
{
lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v_mctx_4980_; lean_object* v_zetaDeltaFVarIds_4981_; lean_object* v_postponed_4982_; lean_object* v_diag_4983_; lean_object* v___x_4985_; uint8_t v_isShared_4986_; uint8_t v_isSharedCheck_4993_; 
v___x_4978_ = lean_st_ref_put(v___y_4955_, v___x_4977_);
v___x_4979_ = lean_st_ref_take(v___y_4958_);
v_mctx_4980_ = lean_ctor_get(v___x_4979_, 0);
v_zetaDeltaFVarIds_4981_ = lean_ctor_get(v___x_4979_, 2);
v_postponed_4982_ = lean_ctor_get(v___x_4979_, 3);
v_diag_4983_ = lean_ctor_get(v___x_4979_, 4);
v_isSharedCheck_4993_ = !lean_is_exclusive(v___x_4979_);
if (v_isSharedCheck_4993_ == 0)
{
lean_object* v_unused_4994_; 
v_unused_4994_ = lean_ctor_get(v___x_4979_, 1);
lean_dec(v_unused_4994_);
v___x_4985_ = v___x_4979_;
v_isShared_4986_ = v_isSharedCheck_4993_;
goto v_resetjp_4984_;
}
else
{
lean_inc(v_diag_4983_);
lean_inc(v_postponed_4982_);
lean_inc(v_zetaDeltaFVarIds_4981_);
lean_inc(v_mctx_4980_);
lean_dec(v___x_4979_);
v___x_4985_ = lean_box(0);
v_isShared_4986_ = v_isSharedCheck_4993_;
goto v_resetjp_4984_;
}
v_resetjp_4984_:
{
lean_object* v___x_4987_; lean_object* v___x_4989_; 
v___x_4987_ = lean_box(0);
if (v_isShared_4986_ == 0)
{
lean_ctor_set(v___x_4985_, 1, v___x_4959_);
v___x_4989_ = v___x_4985_;
goto v_reusejp_4988_;
}
else
{
lean_object* v_reuseFailAlloc_4992_; 
v_reuseFailAlloc_4992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4992_, 0, v_mctx_4980_);
lean_ctor_set(v_reuseFailAlloc_4992_, 1, v___x_4959_);
lean_ctor_set(v_reuseFailAlloc_4992_, 2, v_zetaDeltaFVarIds_4981_);
lean_ctor_set(v_reuseFailAlloc_4992_, 3, v_postponed_4982_);
lean_ctor_set(v_reuseFailAlloc_4992_, 4, v_diag_4983_);
v___x_4989_ = v_reuseFailAlloc_4992_;
goto v_reusejp_4988_;
}
v_reusejp_4988_:
{
lean_object* v___x_4990_; uint8_t v_tag_4991_; 
v___x_4990_ = lean_st_ref_put(v___y_4958_, v___x_4989_);
v_tag_4991_ = 0;
struct lean_results_1 _res = {v___x_4987_, v_tag_4991_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_4998_, lean_object* v_isExporting_4999_, lean_object* v___x_5000_, lean_object* v___y_5001_, lean_object* v___x_5002_, lean_object* v_a_x3f_5003_, lean_object* v___y_5004_){
_start:
{
uint8_t v_isExporting_boxed_5005_; lean_object* v_res_5006_; 
v_isExporting_boxed_5005_ = lean_unbox(v_isExporting_4999_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0(v___y_4998_, v_isExporting_boxed_5005_, v___x_5000_, v___y_5001_, v___x_5002_, v_a_x3f_5003_);
v_res_5006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5006_, 0, _res.v0);
}
lean_dec(v_a_x3f_5003_);
lean_dec(v___y_5001_);
lean_dec(v___y_4998_);
return v_res_5006_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_5007_; lean_object* v___x_5008_; 
v___x_5007_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitConst_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_5008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5008_, 0, v___x_5007_);
return v___x_5008_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5009_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0);
v___x_5010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5010_, 0, v___x_5009_);
lean_ctor_set(v___x_5010_, 1, v___x_5009_);
return v___x_5010_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_5011_; lean_object* v___x_5012_; 
v___x_5011_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0);
v___x_5012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5012_, 0, v___x_5011_);
lean_ctor_set(v___x_5012_, 1, v___x_5011_);
return v___x_5012_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5013_ = lean_unsigned_to_nat(0u);
v___x_5014_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0);
v___x_5015_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5015_, 0, v___x_5014_);
lean_ctor_set(v___x_5015_, 1, v___x_5014_);
lean_ctor_set(v___x_5015_, 2, v___x_5013_);
return v___x_5015_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; 
v___x_5016_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main_spec__2___closed__0);
v___x_5017_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__10);
v___x_5018_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__3);
v___x_5019_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__2);
v___x_5020_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__0);
v___x_5021_ = lean_obj_once(&l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6, &l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6_once, _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___lam__5___closed__6);
v___x_5022_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_5022_, 0, v___x_5021_);
lean_ctor_set(v___x_5022_, 1, v___x_5020_);
lean_ctor_set(v___x_5022_, 2, v___x_5019_);
lean_ctor_set(v___x_5022_, 3, v___x_5020_);
lean_ctor_set(v___x_5022_, 4, v___x_5020_);
lean_ctor_set(v___x_5022_, 5, v___x_5020_);
lean_ctor_set(v___x_5022_, 6, v___x_5018_);
lean_ctor_set(v___x_5022_, 7, v___x_5017_);
lean_ctor_set(v___x_5022_, 8, v___x_5016_);
return v___x_5022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg(lean_object* v_x_5023_, uint8_t v_isExporting_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_){
_start:
{
lean_object* v___x_5030_; lean_object* v_env_5031_; lean_object* v___x_5032_; uint8_t v_isModule_5033_; 
v___x_5030_ = lean_st_ref_get(v___y_5028_);
v_env_5031_ = lean_ctor_get(v___x_5030_, 0);
lean_inc_ref(v_env_5031_);
lean_dec(v___x_5030_);
v___x_5032_ = l_Lean_Environment_header(v_env_5031_);
v_isModule_5033_ = lean_ctor_get_uint8(v___x_5032_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5032_);
if (v_isModule_5033_ == 0)
{
lean_object* v___x_5034_; 
lean_dec_ref(v_env_5031_);
lean_inc(v___y_5028_);
lean_inc_ref(v___y_5027_);
lean_inc(v___y_5026_);
lean_inc_ref(v___y_5025_);
v___x_5034_ = lean_apply_5(v_x_5023_, v___y_5025_, v___y_5026_, v___y_5027_, v___y_5028_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5034_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5034_);
lean_dec_ref(v___x_5034_);
return _res;
}
else
{
uint8_t v_isExporting_5035_; 
v_isExporting_5035_ = lean_ctor_get_uint8(v_env_5031_, sizeof(void*)*13);
lean_dec_ref(v_env_5031_);
if (v_isExporting_5024_ == 0)
{
if (v_isExporting_5035_ == 0)
{
lean_object* v___x_5090_; 
lean_inc(v___y_5028_);
lean_inc_ref(v___y_5027_);
lean_inc(v___y_5026_);
lean_inc_ref(v___y_5025_);
v___x_5090_ = lean_apply_5(v_x_5023_, v___y_5025_, v___y_5026_, v___y_5027_, v___y_5028_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5090_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5090_);
lean_dec_ref(v___x_5090_);
return _res;
}
else
{
goto v___jp_5036_;
}
}
else
{
if (v_isExporting_5035_ == 0)
{
goto v___jp_5036_;
}
else
{
lean_object* v___x_5091_; 
lean_inc(v___y_5028_);
lean_inc_ref(v___y_5027_);
lean_inc(v___y_5026_);
lean_inc_ref(v___y_5025_);
v___x_5091_ = lean_apply_5(v_x_5023_, v___y_5025_, v___y_5026_, v___y_5027_, v___y_5028_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5091_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5091_);
lean_dec_ref(v___x_5091_);
return _res;
}
}
v___jp_5036_:
{
lean_object* v___x_5037_; lean_object* v_env_5038_; lean_object* v_nextMacroScope_5039_; lean_object* v_ngen_5040_; lean_object* v_auxDeclNGen_5041_; lean_object* v_traceState_5042_; lean_object* v_recordedDeps_5043_; lean_object* v_messages_5044_; lean_object* v_infoState_5045_; lean_object* v_snapshotTasks_5046_; lean_object* v___x_5048_; uint8_t v_isShared_5049_; uint8_t v_isSharedCheck_5088_; 
v___x_5037_ = lean_st_ref_take(v___y_5028_);
v_env_5038_ = lean_ctor_get(v___x_5037_, 0);
v_nextMacroScope_5039_ = lean_ctor_get(v___x_5037_, 1);
v_ngen_5040_ = lean_ctor_get(v___x_5037_, 2);
v_auxDeclNGen_5041_ = lean_ctor_get(v___x_5037_, 3);
v_traceState_5042_ = lean_ctor_get(v___x_5037_, 4);
v_recordedDeps_5043_ = lean_ctor_get(v___x_5037_, 6);
v_messages_5044_ = lean_ctor_get(v___x_5037_, 7);
v_infoState_5045_ = lean_ctor_get(v___x_5037_, 8);
v_snapshotTasks_5046_ = lean_ctor_get(v___x_5037_, 9);
v_isSharedCheck_5088_ = !lean_is_exclusive(v___x_5037_);
if (v_isSharedCheck_5088_ == 0)
{
lean_object* v_unused_5089_; 
v_unused_5089_ = lean_ctor_get(v___x_5037_, 5);
lean_dec(v_unused_5089_);
v___x_5048_ = v___x_5037_;
v_isShared_5049_ = v_isSharedCheck_5088_;
goto v_resetjp_5047_;
}
else
{
lean_inc(v_snapshotTasks_5046_);
lean_inc(v_infoState_5045_);
lean_inc(v_messages_5044_);
lean_inc(v_recordedDeps_5043_);
lean_inc(v_traceState_5042_);
lean_inc(v_auxDeclNGen_5041_);
lean_inc(v_ngen_5040_);
lean_inc(v_nextMacroScope_5039_);
lean_inc(v_env_5038_);
lean_dec(v___x_5037_);
v___x_5048_ = lean_box(0);
v_isShared_5049_ = v_isSharedCheck_5088_;
goto v_resetjp_5047_;
}
v_resetjp_5047_:
{
lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___x_5053_; 
v___x_5050_ = l_Lean_Environment_setExporting(v_env_5038_, v_isExporting_5024_);
v___x_5051_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__1);
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 5, v___x_5051_);
lean_ctor_set(v___x_5048_, 0, v___x_5050_);
v___x_5053_ = v___x_5048_;
goto v_reusejp_5052_;
}
else
{
lean_object* v_reuseFailAlloc_5087_; 
v_reuseFailAlloc_5087_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5087_, 0, v___x_5050_);
lean_ctor_set(v_reuseFailAlloc_5087_, 1, v_nextMacroScope_5039_);
lean_ctor_set(v_reuseFailAlloc_5087_, 2, v_ngen_5040_);
lean_ctor_set(v_reuseFailAlloc_5087_, 3, v_auxDeclNGen_5041_);
lean_ctor_set(v_reuseFailAlloc_5087_, 4, v_traceState_5042_);
lean_ctor_set(v_reuseFailAlloc_5087_, 5, v___x_5051_);
lean_ctor_set(v_reuseFailAlloc_5087_, 6, v_recordedDeps_5043_);
lean_ctor_set(v_reuseFailAlloc_5087_, 7, v_messages_5044_);
lean_ctor_set(v_reuseFailAlloc_5087_, 8, v_infoState_5045_);
lean_ctor_set(v_reuseFailAlloc_5087_, 9, v_snapshotTasks_5046_);
v___x_5053_ = v_reuseFailAlloc_5087_;
goto v_reusejp_5052_;
}
v_reusejp_5052_:
{
lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v_mctx_5056_; lean_object* v_zetaDeltaFVarIds_5057_; lean_object* v_postponed_5058_; lean_object* v_diag_5059_; lean_object* v___x_5061_; uint8_t v_isShared_5062_; uint8_t v_isSharedCheck_5085_; 
v___x_5054_ = lean_st_ref_put(v___y_5028_, v___x_5053_);
v___x_5055_ = lean_st_ref_take(v___y_5026_);
v_mctx_5056_ = lean_ctor_get(v___x_5055_, 0);
v_zetaDeltaFVarIds_5057_ = lean_ctor_get(v___x_5055_, 2);
v_postponed_5058_ = lean_ctor_get(v___x_5055_, 3);
v_diag_5059_ = lean_ctor_get(v___x_5055_, 4);
v_isSharedCheck_5085_ = !lean_is_exclusive(v___x_5055_);
if (v_isSharedCheck_5085_ == 0)
{
lean_object* v_unused_5086_; 
v_unused_5086_ = lean_ctor_get(v___x_5055_, 1);
lean_dec(v_unused_5086_);
v___x_5061_ = v___x_5055_;
v_isShared_5062_ = v_isSharedCheck_5085_;
goto v_resetjp_5060_;
}
else
{
lean_inc(v_diag_5059_);
lean_inc(v_postponed_5058_);
lean_inc(v_zetaDeltaFVarIds_5057_);
lean_inc(v_mctx_5056_);
lean_dec(v___x_5055_);
v___x_5061_ = lean_box(0);
v_isShared_5062_ = v_isSharedCheck_5085_;
goto v_resetjp_5060_;
}
v_resetjp_5060_:
{
lean_object* v___x_5063_; lean_object* v___x_5065_; 
v___x_5063_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___closed__4);
if (v_isShared_5062_ == 0)
{
lean_ctor_set(v___x_5061_, 1, v___x_5063_);
v___x_5065_ = v___x_5061_;
goto v_reusejp_5064_;
}
else
{
lean_object* v_reuseFailAlloc_5084_; 
v_reuseFailAlloc_5084_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5084_, 0, v_mctx_5056_);
lean_ctor_set(v_reuseFailAlloc_5084_, 1, v___x_5063_);
lean_ctor_set(v_reuseFailAlloc_5084_, 2, v_zetaDeltaFVarIds_5057_);
lean_ctor_set(v_reuseFailAlloc_5084_, 3, v_postponed_5058_);
lean_ctor_set(v_reuseFailAlloc_5084_, 4, v_diag_5059_);
v___x_5065_ = v_reuseFailAlloc_5084_;
goto v_reusejp_5064_;
}
v_reusejp_5064_:
{
lean_object* v___x_5066_; lean_object* v_r_5067_; 
v___x_5066_ = lean_st_ref_put(v___y_5026_, v___x_5065_);
lean_inc(v___y_5028_);
lean_inc_ref(v___y_5027_);
lean_inc(v___y_5026_);
lean_inc_ref(v___y_5025_);
v_r_5067_ = lean_apply_5(v_x_5023_, v___y_5025_, v___y_5026_, v___y_5027_, v___y_5028_, lean_box(0));
if (lean_ptr_tag(v_r_5067_) == 0)
{
lean_object* v_a_5068_; lean_object* v___x_5070_; uint8_t v_isShared_5071_; uint8_t v_isSharedCheck_5078_; 
v_a_5068_ = lean_ctor_get(v_r_5067_, 0);
v_isSharedCheck_5078_ = !lean_is_exclusive(v_r_5067_);
if (v_isSharedCheck_5078_ == 0)
{
v___x_5070_ = v_r_5067_;
v_isShared_5071_ = v_isSharedCheck_5078_;
goto v_resetjp_5069_;
}
else
{
lean_inc(v_a_5068_);
lean_dec(v_r_5067_);
v___x_5070_ = lean_box(0);
v_isShared_5071_ = v_isSharedCheck_5078_;
goto v_resetjp_5069_;
}
v_resetjp_5069_:
{
lean_object* v___x_5073_; 
lean_inc(v_a_5068_);
if (v_isShared_5071_ == 0)
{
lean_ctor_set_tag(v___x_5070_, 1);
v___x_5073_ = v___x_5070_;
goto v_reusejp_5072_;
}
else
{
lean_object* v_reuseFailAlloc_5077_; 
v_reuseFailAlloc_5077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5077_, 0, v_a_5068_);
v___x_5073_ = v_reuseFailAlloc_5077_;
goto v_reusejp_5072_;
}
v_reusejp_5072_:
{
lean_object* v___y_5074_; uint8_t v___y_5075_; uint8_t v_tag_5076_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0(v___y_5028_, v_isExporting_5035_, v___x_5051_, v___y_5026_, v___x_5063_, v___x_5073_);
v___y_5074_ = _res.v0;
v___y_5075_ = _res.v1;
}
lean_dec_ref(v___x_5073_);
lean_dec(v___y_5074_);
v_tag_5076_ = 0;
struct lean_results_1 _res = {v_a_5068_, v_tag_5076_};
return _res;
}
}
}
else
{
lean_object* v_a_5079_; lean_object* v___x_5080_; lean_object* v___y_5081_; uint8_t v___y_5082_; uint8_t v_tag_5083_; 
v_a_5079_ = lean_ctor_get(v_r_5067_, 0);
lean_inc(v_a_5079_);
lean_dec_ref_known(v_r_5067_, 1);
v___x_5080_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___lam__0(v___y_5028_, v_isExporting_5035_, v___x_5051_, v___y_5026_, v___x_5063_, v___x_5080_);
v___y_5081_ = _res.v0;
v___y_5082_ = _res.v1;
}
lean_dec(v___y_5081_);
v_tag_5083_ = 1;
struct lean_results_1 _res = {v_a_5079_, v_tag_5083_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg___boxed(lean_object* v_x_5092_, lean_object* v_isExporting_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_, lean_object* v___y_5096_, lean_object* v___y_5097_, lean_object* v___y_5098_){
_start:
{
uint8_t v_isExporting_boxed_5099_; lean_object* v_res_5100_; 
v_isExporting_boxed_5099_ = lean_unbox(v_isExporting_5093_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg(v_x_5092_, v_isExporting_boxed_5099_, v___y_5094_, v___y_5095_, v___y_5096_, v___y_5097_);
v_res_5100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5100_, 0, _res.v0);
}
lean_dec(v___y_5097_);
lean_dec_ref(v___y_5096_);
lean_dec(v___y_5095_);
lean_dec_ref(v___y_5094_);
return v_res_5100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg(lean_object* v_x_5101_, uint8_t v_when_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_, lean_object* v___y_5105_, lean_object* v___y_5106_){
_start:
{
if (v_when_5102_ == 0)
{
lean_object* v___x_5108_; 
lean_inc(v___y_5106_);
lean_inc_ref(v___y_5105_);
lean_inc(v___y_5104_);
lean_inc_ref(v___y_5103_);
v___x_5108_ = lean_apply_5(v_x_5101_, v___y_5103_, v___y_5104_, v___y_5105_, v___y_5106_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5108_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5108_);
lean_dec_ref(v___x_5108_);
return _res;
}
else
{
uint8_t v___x_5109_; 
v___x_5109_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg(v_x_5101_, v___x_5109_, v___y_5103_, v___y_5104_, v___y_5105_, v___y_5106_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg___boxed(lean_object* v_x_5112_, lean_object* v_when_5113_, lean_object* v___y_5114_, lean_object* v___y_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_){
_start:
{
uint8_t v_when_boxed_5119_; lean_object* v_res_5120_; 
v_when_boxed_5119_ = lean_unbox(v_when_5113_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg(v_x_5112_, v_when_boxed_5119_, v___y_5114_, v___y_5115_, v___y_5116_, v___y_5117_);
v_res_5120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5120_, 0, _res.v0);
}
lean_dec(v___y_5117_);
lean_dec_ref(v___y_5116_);
lean_dec(v___y_5115_);
lean_dec_ref(v___y_5114_);
return v_res_5120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letToHave___lam__0(lean_object* v_e_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_, lean_object* v___y_5125_){
_start:
{
lean_object* v___y_5127_; uint8_t v___y_5128_; lean_object* v___x_5129_; uint8_t v___x_5130_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_letToHave_spec__0___redArg(v_e_5121_, v___y_5123_);
v___y_5127_ = _res.v0;
v___y_5128_ = _res.v1;
}
v___x_5129_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___boxed), 6, 1);
lean_closure_set(v___x_5129_, 0, v___y_5127_);
v___x_5130_ = 1;
return l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg(v___x_5129_, v___x_5130_, v___y_5122_, v___y_5123_, v___y_5124_, v___y_5125_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letToHave___lam__0___boxed(lean_object* v_e_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_){
_start:
{
lean_object* v_res_5139_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave___lam__0(v_e_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_);
v_res_5139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5139_, 0, _res.v0);
}
lean_dec(v___y_5137_);
lean_dec_ref(v___y_5136_);
lean_dec(v___y_5135_);
lean_dec_ref(v___y_5134_);
return v_res_5139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_letToHave(lean_object* v_e_5141_, lean_object* v_a_5142_, lean_object* v_a_5143_, lean_object* v_a_5144_, lean_object* v_a_5145_){
_start:
{
lean_object* v___f_5147_; lean_object* v___x_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; lean_object* v___y_5151_; uint8_t v___y_5152_; 
v___f_5147_ = lean_alloc_closure((void*)(l_Lean_Meta_letToHave___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5147_, 0, v_e_5141_);
v___x_5148_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5144_);
v___x_5149_ = ((lean_object*)(l_Lean_Meta_letToHave___closed__0));
v___x_5150_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_letToHave_spec__2___redArg(v___x_5149_, v___x_5148_, v___f_5147_, v___x_5150_, v_a_5142_, v_a_5143_, v_a_5144_, v_a_5145_);
v___y_5151_ = _res.v0;
v___y_5152_ = _res.v1;
}
lean_dec_ref(v___x_5148_);
struct lean_results_1 _res = {v___y_5151_, v___y_5152_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_letToHave___boxed(lean_object* v_e_5153_, lean_object* v_a_5154_, lean_object* v_a_5155_, lean_object* v_a_5156_, lean_object* v_a_5157_, lean_object* v_a_5158_){
_start:
{
lean_object* v_res_5159_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v_e_5153_, v_a_5154_, v_a_5155_, v_a_5156_, v_a_5157_);
v_res_5159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5159_, 0, _res.v0);
}
lean_dec(v_a_5157_);
lean_dec_ref(v_a_5156_);
lean_dec(v_a_5155_);
lean_dec_ref(v_a_5154_);
return v_res_5159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1(lean_object* v_00_u03b1_5160_, lean_object* v_x_5161_, uint8_t v_when_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_, lean_object* v___y_5166_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___redArg(v_x_5161_, v_when_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1___boxed(lean_object* v_00_u03b1_5170_, lean_object* v_x_5171_, lean_object* v_when_5172_, lean_object* v___y_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_){
_start:
{
uint8_t v_when_boxed_5178_; lean_object* v_res_5179_; 
v_when_boxed_5178_ = lean_unbox(v_when_5172_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1(v_00_u03b1_5170_, v_x_5171_, v_when_boxed_5178_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_);
v_res_5179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5179_, 0, _res.v0);
}
lean_dec(v___y_5176_);
lean_dec_ref(v___y_5175_);
lean_dec(v___y_5174_);
lean_dec_ref(v___y_5173_);
return v_res_5179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1(lean_object* v_00_u03b1_5180_, lean_object* v_x_5181_, uint8_t v_isExporting_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_, lean_object* v___y_5186_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___redArg(v_x_5181_, v_isExporting_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1___boxed(lean_object* v_00_u03b1_5190_, lean_object* v_x_5191_, lean_object* v_isExporting_5192_, lean_object* v___y_5193_, lean_object* v___y_5194_, lean_object* v___y_5195_, lean_object* v___y_5196_, lean_object* v___y_5197_){
_start:
{
uint8_t v_isExporting_boxed_5198_; lean_object* v_res_5199_; 
v_isExporting_boxed_5198_ = lean_unbox(v_isExporting_5192_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_letToHave_spec__1_spec__1(v_00_u03b1_5190_, v_x_5191_, v_isExporting_boxed_5198_, v___y_5193_, v___y_5194_, v___y_5195_, v___y_5196_);
v_res_5199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5199_, 0, _res.v0);
}
lean_dec(v___y_5196_);
lean_dec_ref(v___y_5195_);
lean_dec(v___y_5194_);
lean_dec_ref(v___y_5193_);
return v_res_5199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5256_; uint8_t v___x_5257_; lean_object* v___x_5258_; lean_object* v___y_5259_; uint8_t v___y_5260_; 
v___x_5256_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_main___closed__0));
v___x_5257_ = 0;
v___x_5258_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_5256_, v___x_5257_, v___x_5258_);
v___y_5259_ = _res.v0;
v___y_5260_ = _res.v1;
}
if (v___y_5260_ == 0)
{
lean_object* v___x_5261_; 
lean_dec(v___y_5259_);
v___x_5261_ = ((lean_object*)(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_visitLambdaLet_finalize___closed__3));
return l_Lean_registerTraceClass(v___x_5261_, v___x_5257_, v___x_5258_);
}
else
{
struct lean_results_1 _res = {v___y_5259_, v___y_5260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2____boxed(lean_object* v_a_5264_){
_start:
{
lean_object* v_res_5265_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2_();
v_res_5265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5265_, 0, _res.v0);
}
return v_res_5265_;
}
}
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_ReservedNameAction(uint8_t builtin);
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectMVars(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_LetToHave(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_LetToHave_instInhabitedResult_default = _init_l_Lean_Meta_LetToHave_instInhabitedResult_default();
lean_mark_persistent(l_Lean_Meta_LetToHave_instInhabitedResult_default);
l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instInhabitedResult = _init_l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instInhabitedResult();
lean_mark_persistent(l___private_Lean_Meta_LetToHave_0__Lean_Meta_LetToHave_instInhabitedResult);
res = l___private_Lean_Meta_LetToHave_0__Lean_Meta_initFn_00___x40_Lean_Meta_LetToHave_1606831773____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_LetToHave(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_ReservedNameAction(uint8_t builtin);
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectMVars(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_LetToHave(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_LetToHave(builtin);
}
#ifdef __cplusplus
}
#endif
