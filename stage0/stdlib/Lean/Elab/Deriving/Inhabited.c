// Lean compiler output
// Module: Lean.Elab.Deriving.Inhabited
// Imports: public import Lean.Elab.Deriving.Basic import Lean.Elab.Deriving.Util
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isInductiveCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Elab_Deriving_mkContext(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Lean_mkCIdent(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecls(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
uint32_t l_Lean_getMaxHeight(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Expr_isFVar___boxed(lean_object*);
extern lean_object* l_Lean_ForEachExprWhere_initCache;
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_mod(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_runST___redArg(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getMVarsNoDelayed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_inlineExprTrailing(lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Elab_Term_elabTermAndSynthesize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorryImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withDeclName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_registerDerivingHandler(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Deriving"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "inhabited"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(195, 196, 35, 37, 101, 57, 52, 43)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(101, 188, 179, 164, 47, 207, 0, 158)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "adding local instance "};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__8;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Inhabited"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 88, 86, 106, 191, 136, 33, 185)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "inst"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(170, 188, 240, 205, 110, 63, 170, 91)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isFVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10_spec__11(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "implicitBinder"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__5_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(39, 181, 62, 102, 86, 14, 161, 96)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__7_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__8_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__9 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__9_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__11 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__11_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instBinder"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__12 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__12_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(198, 219, 89, 171, 221, 95, 22, 227)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__14 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__14_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__15 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__15_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__15_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__18 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__18_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1_value)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__19 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__19_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__19_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__20 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__20_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__18_value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__20_value)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__21 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__21_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__22 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__22_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__0_value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__2_value),LEAN_SCALAR_PTR_LITERAL(141, 201, 75, 195, 250, 223, 114, 184)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__4 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__6 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__6_value),LEAN_SCALAR_PTR_LITERAL(157, 246, 223, 221, 242, 35, 238, 117)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__8 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__8_value),LEAN_SCALAR_PTR_LITERAL(0, 165, 146, 53, 36, 89, 7, 202)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instance"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__10 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__10_value),LEAN_SCALAR_PTR_LITERAL(37, 156, 84, 218, 244, 57, 142, 153)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__12 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__12_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__14 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__14_value),LEAN_SCALAR_PTR_LITERAL(243, 92, 136, 33, 216, 98, 92, 25)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "declSig"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__16 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__16_value),LEAN_SCALAR_PTR_LITERAL(22, 101, 130, 251, 183, 19, 113, 82)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__18 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__18_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__18_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__20 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__20_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValSimple"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__21 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__21_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__5_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__21_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 47, 248, 145, 185, 135, 188)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__23 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__23_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "anonymousCtor"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__24 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__24_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__24_value),LEAN_SCALAR_PTR_LITERAL(56, 53, 154, 97, 179, 232, 94, 186)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__26 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__26_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__27 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__27_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__28 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__28_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__29 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__29_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__28_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__29_value),LEAN_SCALAR_PTR_LITERAL(245, 187, 99, 45, 217, 244, 244, 120)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "synthesizing Inhabited instance for"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__7___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "value:"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "using structure instance elaborator"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "using constructor `"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6_spec__6___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Elab.Deriving.Inhabited"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "_private.Lean.Elab.Deriving.Inhabited.0.Lean.Elab.Deriving.mkInhabitedInstanceUsing.mkDefaultValue"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "assertion violation: insts'.size == usedInstIdxs.size\n      "};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__3;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "inhabited instance using"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__4 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__5;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "(assuming parameters "};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__6 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__7;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " are inhabited)"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__8 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__9;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__10;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "default value contains metavariables"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__11 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__12;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "cannot unify"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__13 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__13_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "\nand type of constructor"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__15 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__15_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "structInstDefault"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__17 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__17_value),LEAN_SCALAR_PTR_LITERAL(45, 130, 215, 216, 160, 223, 59, 11)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "struct_inst_default%"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__0(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__1;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "defined "};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__3;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__7;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__8;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__9;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "error: "};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "failed to generate `Inhabited` instance for `"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInhabitedInstanceHandler(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__0_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__0_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__0_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__1_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__1_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__1_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__2_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__1_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__2_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__2_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__3_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__2_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__3_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__3_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__4_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__3_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__4_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__4_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__5_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__4_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(202, 58, 65, 192, 197, 114, 188, 72)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__5_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__5_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__6_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__5_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 164, 70, 31, 206, 252, 238, 147)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__6_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__6_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__7_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__6_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(140, 194, 148, 125, 144, 72, 62, 221)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__7_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__7_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__8_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__7_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(13, 4, 236, 13, 233, 47, 93, 25)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__8_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__8_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__9_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__8_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 114, 45, 173, 48, 103, 133, 91)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__9_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__9_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__10_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__9_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 110, 74, 211, 44, 224, 59, 89)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__10_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__10_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__11_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__11_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__11_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__12_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__10_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__11_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(92, 17, 103, 136, 133, 202, 5, 190)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__12_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__12_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__13_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__13_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__13_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__14_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__12_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__13_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 134, 54, 140, 94, 30, 17, 110)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__14_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__14_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__15_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__14_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(192, 173, 29, 242, 158, 136, 98, 37)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__15_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__15_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__16_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__15_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 34, 34, 83, 128, 253, 59, 163)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__16_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__16_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__17_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__16_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 201, 103, 246, 90, 145, 218, 30)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__17_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__17_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__18_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__17_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 85, 122, 167, 214, 70, 252, 158)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__18_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__18_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__19_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__18_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1810264634) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(173, 158, 179, 196, 115, 230, 94, 231)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__19_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__19_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__20_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__20_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__20_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__21_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__19_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__20_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(206, 194, 80, 207, 143, 169, 212, 250)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__21_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__21_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__22_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__22_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__22_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__23_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__21_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__22_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(162, 130, 173, 197, 75, 117, 10, 48)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__23_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__23_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__24_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__23_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(59, 196, 71, 140, 178, 60, 124, 70)}};
static const lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__24_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__24_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v_b_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___x_10_; 
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_3_);
lean_inc_ref(v___y_2_);
v___x_10_ = lean_apply_8(v_k_1_, v_b_4_, v___y_2_, v___y_3_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_10_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_10_);
lean_dec_ref(v___x_10_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___lam__0___boxed(lean_object* v_k_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v_b_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___lam__0(v_k_11_, v___y_12_, v___y_13_, v_b_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec(v___y_18_);
lean_dec_ref(v___y_17_);
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_13_);
lean_dec_ref(v___y_12_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg(lean_object* v_name_21_, uint8_t v_bi_22_, lean_object* v_type_23_, lean_object* v_k_24_, uint8_t v_kind_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v___f_33_; lean_object* v___y_34_; uint8_t v___y_35_; 
lean_inc(v___y_27_);
lean_inc_ref(v___y_26_);
v___f_33_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_33_, 0, v_k_24_);
lean_closure_set(v___f_33_, 1, v___y_26_);
lean_closure_set(v___f_33_, 2, v___y_27_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_21_, v_bi_22_, v_type_23_, v___f_33_, v_kind_25_, v___y_28_, v___y_29_, v___y_30_, v___y_31_);
v___y_34_ = _res.v0;
v___y_35_ = _res.v1;
}
if (v___y_35_ == 0)
{
struct lean_results_1 _res = {v___y_34_, v___y_35_};
return _res;
}
else
{
uint8_t v_tag_36_; 
v_tag_36_ = 1;
struct lean_results_1 _res = {v___y_34_, v_tag_36_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg___boxed(lean_object* v_name_37_, lean_object* v_bi_38_, lean_object* v_type_39_, lean_object* v_k_40_, lean_object* v_kind_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
uint8_t v_bi_boxed_49_; uint8_t v_kind_boxed_50_; lean_object* v_res_51_; 
v_bi_boxed_49_ = lean_unbox(v_bi_38_);
v_kind_boxed_50_ = lean_unbox(v_kind_41_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg(v_name_37_, v_bi_boxed_49_, v_type_39_, v_k_40_, v_kind_boxed_50_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1(lean_object* v_00_u03b1_52_, lean_object* v_name_53_, uint8_t v_bi_54_, lean_object* v_type_55_, lean_object* v_k_56_, uint8_t v_kind_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg(v_name_53_, v_bi_54_, v_type_55_, v_k_56_, v_kind_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___boxed(lean_object* v_00_u03b1_67_, lean_object* v_name_68_, lean_object* v_bi_69_, lean_object* v_type_70_, lean_object* v_k_71_, lean_object* v_kind_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
uint8_t v_bi_boxed_80_; uint8_t v_kind_boxed_81_; lean_object* v_res_82_; 
v_bi_boxed_80_ = lean_unbox(v_bi_69_);
v_kind_boxed_81_ = lean_unbox(v_kind_72_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1(v_00_u03b1_67_, v_name_68_, v_bi_boxed_80_, v_type_70_, v_k_71_, v_kind_boxed_81_, v___y_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0(lean_object* v_msgData_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
lean_object* v___x_89_; lean_object* v_env_90_; uint8_t v___x_91_; lean_object* v_env_92_; lean_object* v___x_93_; lean_object* v_toCold_94_; lean_object* v_mctx_95_; lean_object* v_lctx_96_; lean_object* v_options_97_; lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v___x_89_ = lean_st_ref_get(v___y_87_);
v_env_90_ = lean_ctor_get(v___x_89_, 0);
lean_inc_ref(v_env_90_);
lean_dec(v___x_89_);
v___x_91_ = 0;
v_env_92_ = l_Lean_Environment_setRecordingDeps(v_env_90_, v___x_91_);
v___x_93_ = lean_st_ref_get(v___y_85_);
v_toCold_94_ = lean_ctor_get(v___y_86_, 0);
v_mctx_95_ = lean_ctor_get(v___x_93_, 0);
lean_inc_ref(v_mctx_95_);
lean_dec(v___x_93_);
v_lctx_96_ = lean_ctor_get(v___y_84_, 2);
v_options_97_ = lean_ctor_get(v_toCold_94_, 2);
lean_inc_ref(v_options_97_);
lean_inc_ref(v_lctx_96_);
v___x_98_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_98_, 0, v_env_92_);
lean_ctor_set(v___x_98_, 1, v_mctx_95_);
lean_ctor_set(v___x_98_, 2, v_lctx_96_);
lean_ctor_set(v___x_98_, 3, v_options_97_);
v___x_99_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v_msgData_83_);
v_tag_100_ = 0;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0___boxed(lean_object* v_msgData_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0(v_msgData_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(lean_object* v_cls_111_, lean_object* v_msg_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v_ref_118_; lean_object* v___y_119_; uint8_t v___y_120_; lean_object* v___x_121_; lean_object* v_traceState_122_; lean_object* v_env_123_; lean_object* v_nextMacroScope_124_; lean_object* v_ngen_125_; lean_object* v_auxDeclNGen_126_; lean_object* v_cache_127_; lean_object* v_recordedDeps_128_; lean_object* v_messages_129_; lean_object* v_infoState_130_; lean_object* v_snapshotTasks_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_159_; 
v_ref_118_ = lean_ctor_get(v___y_115_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0(v_msg_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
v___x_121_ = lean_st_ref_take(v___y_116_);
v_traceState_122_ = lean_ctor_get(v___x_121_, 4);
v_env_123_ = lean_ctor_get(v___x_121_, 0);
v_nextMacroScope_124_ = lean_ctor_get(v___x_121_, 1);
v_ngen_125_ = lean_ctor_get(v___x_121_, 2);
v_auxDeclNGen_126_ = lean_ctor_get(v___x_121_, 3);
v_cache_127_ = lean_ctor_get(v___x_121_, 5);
v_recordedDeps_128_ = lean_ctor_get(v___x_121_, 6);
v_messages_129_ = lean_ctor_get(v___x_121_, 7);
v_infoState_130_ = lean_ctor_get(v___x_121_, 8);
v_snapshotTasks_131_ = lean_ctor_get(v___x_121_, 9);
v_isSharedCheck_159_ = !lean_is_exclusive(v___x_121_);
if (v_isSharedCheck_159_ == 0)
{
v___x_133_ = v___x_121_;
v_isShared_134_ = v_isSharedCheck_159_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_snapshotTasks_131_);
lean_inc(v_infoState_130_);
lean_inc(v_messages_129_);
lean_inc(v_recordedDeps_128_);
lean_inc(v_cache_127_);
lean_inc(v_traceState_122_);
lean_inc(v_auxDeclNGen_126_);
lean_inc(v_ngen_125_);
lean_inc(v_nextMacroScope_124_);
lean_inc(v_env_123_);
lean_dec(v___x_121_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_159_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
uint64_t v_tid_135_; lean_object* v_traces_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_158_; 
v_tid_135_ = lean_ctor_get_uint64(v_traceState_122_, sizeof(void*)*1);
v_traces_136_ = lean_ctor_get(v_traceState_122_, 0);
v_isSharedCheck_158_ = !lean_is_exclusive(v_traceState_122_);
if (v_isSharedCheck_158_ == 0)
{
v___x_138_ = v_traceState_122_;
v_isShared_139_ = v_isSharedCheck_158_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_traces_136_);
lean_dec(v_traceState_122_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_158_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_140_; lean_object* v___x_141_; double v___x_142_; uint8_t v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_151_; 
v___x_140_ = lean_box(0);
v___x_141_ = lean_box(0);
v___x_142_ = lean_float_of_bits(0ULL);
v___x_143_ = 0;
v___x_144_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0));
v___x_145_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_145_, 0, v_cls_111_);
lean_ctor_set(v___x_145_, 1, v___x_141_);
lean_ctor_set(v___x_145_, 2, v___x_144_);
lean_ctor_set_float(v___x_145_, sizeof(void*)*3, v___x_142_);
lean_ctor_set_float(v___x_145_, sizeof(void*)*3 + 8, v___x_142_);
lean_ctor_set_uint8(v___x_145_, sizeof(void*)*3 + 16, v___x_143_);
v___x_146_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__1));
v___x_147_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_147_, 0, v___x_145_);
lean_ctor_set(v___x_147_, 1, v___y_119_);
lean_ctor_set(v___x_147_, 2, v___x_146_);
lean_inc(v_ref_118_);
v___x_148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_148_, 0, v_ref_118_);
lean_ctor_set(v___x_148_, 1, v___x_147_);
v___x_149_ = l_Lean_PersistentArray_push___redArg(v_traces_136_, v___x_148_);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 0, v___x_149_);
v___x_151_ = v___x_138_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v___x_149_);
lean_ctor_set_uint64(v_reuseFailAlloc_157_, sizeof(void*)*1, v_tid_135_);
v___x_151_ = v_reuseFailAlloc_157_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
lean_object* v___x_153_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 4, v___x_151_);
v___x_153_ = v___x_133_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_env_123_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_nextMacroScope_124_);
lean_ctor_set(v_reuseFailAlloc_156_, 2, v_ngen_125_);
lean_ctor_set(v_reuseFailAlloc_156_, 3, v_auxDeclNGen_126_);
lean_ctor_set(v_reuseFailAlloc_156_, 4, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_156_, 5, v_cache_127_);
lean_ctor_set(v_reuseFailAlloc_156_, 6, v_recordedDeps_128_);
lean_ctor_set(v_reuseFailAlloc_156_, 7, v_messages_129_);
lean_ctor_set(v_reuseFailAlloc_156_, 8, v_infoState_130_);
lean_ctor_set(v_reuseFailAlloc_156_, 9, v_snapshotTasks_131_);
v___x_153_ = v_reuseFailAlloc_156_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
lean_object* v___x_154_; uint8_t v_tag_155_; 
v___x_154_ = lean_st_ref_put(v___y_116_, v___x_153_);
v_tag_155_ = 0;
struct lean_results_1 _res = {v___x_140_, v_tag_155_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___boxed(lean_object* v_cls_160_, lean_object* v_msg_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v_cls_160_, v_msg_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
return v_res_167_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6(void){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_178_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_179_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__5));
v___x_180_ = l_Lean_Name_append(v___x_179_, v___x_178_);
return v___x_180_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__8(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__7));
v___x_183_ = l_Lean_stringToMessageData(v___x_182_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___boxed(lean_object* v_a_187_, lean_object* v___x_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_k_191_, lean_object* v_tail_192_, lean_object* v_a_193_, lean_object* v_inst_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0(v_a_187_, v___x_188_, v_a_189_, v_a_190_, v_k_191_, v_tail_192_, v_a_193_, v_inst_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v___x_188_);
return v_res_202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg(lean_object* v_k_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
if (!lean_is_scalar(v_a_207_))
{
lean_object* v_head_219_; lean_object* v_tail_220_; lean_object* v___y_222_; lean_object* v_a_223_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___y_234_; uint8_t v___y_235_; 
v_head_219_ = lean_ctor_get(v_a_207_, 0);
lean_inc(v_head_219_);
v_tail_220_ = lean_ctor_get(v_a_207_, 1);
lean_inc(v_tail_220_);
lean_dec_ref_known(v_a_207_, 2);
v___x_230_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1));
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_mk_empty_array_with_capacity(v___x_231_);
v___x_233_ = lean_array_push(v___x_232_, v_head_219_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_230_, v___x_233_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
lean_object* v___f_236_; uint8_t v___x_237_; lean_object* v___y_238_; uint8_t v___y_239_; 
lean_inc_n(v___y_234_, 2);
lean_inc(v_tail_220_);
lean_inc_ref(v_k_206_);
lean_inc(v_a_210_);
lean_inc_ref(v_a_209_);
lean_inc(v_a_208_);
v___f_236_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___boxed), 15, 7);
lean_closure_set(v___f_236_, 0, v_a_208_);
lean_closure_set(v___f_236_, 1, v___x_231_);
lean_closure_set(v___f_236_, 2, v_a_209_);
lean_closure_set(v___f_236_, 3, v_a_210_);
lean_closure_set(v___f_236_, 4, v_k_206_);
lean_closure_set(v___f_236_, 5, v_tail_220_);
lean_closure_set(v___f_236_, 6, v___y_234_);
v___x_237_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_check(v___y_234_, v___x_237_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
lean_dec(v___y_238_);
v___x_240_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__3));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_240_, v_a_215_, v_a_216_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
uint8_t v___x_243_; uint8_t v___x_244_; lean_object* v___x_245_; 
v___x_243_ = 3;
v___x_244_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__1___redArg(v___y_241_, v___x_243_, v___y_234_, v___f_236_, v___x_244_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___x_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_245_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_245_) == 0)
{
lean_dec(v_tail_220_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_k_206_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_245_);
lean_dec_ref(v___x_245_);
return _res;
}
else
{
lean_object* v_a_246_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_a_246_);
v___y_222_ = v___x_245_;
v_a_223_ = v_a_246_;
goto v___jp_221_;
}
}
else
{
lean_object* v___x_247_; 
lean_dec_ref(v___f_236_);
lean_dec(v___y_234_);
lean_inc(v___y_241_);
v___x_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_247_, 0, v___y_241_);
v___y_222_ = v___x_247_;
v_a_223_ = v___y_241_;
goto v___jp_221_;
}
}
else
{
lean_object* v___x_248_; 
lean_dec_ref(v___f_236_);
lean_dec(v___y_234_);
lean_inc(v___y_238_);
v___x_248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_248_, 0, v___y_238_);
v___y_222_ = v___x_248_;
v_a_223_ = v___y_238_;
goto v___jp_221_;
}
}
else
{
lean_object* v___x_249_; 
lean_inc(v___y_234_);
v___x_249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_249_, 0, v___y_234_);
v___y_222_ = v___x_249_;
v_a_223_ = v___y_234_;
goto v___jp_221_;
}
v___jp_221_:
{
uint8_t v___x_224_; 
v___x_224_ = l_Lean_Exception_isInterrupt(v_a_223_);
if (v___x_224_ == 0)
{
uint8_t v___x_225_; 
v___x_225_ = l_Lean_Exception_isRuntime(v_a_223_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; 
lean_dec_ref(v___y_222_);
v___x_226_ = lean_unsigned_to_nat(1u);
v___x_227_ = lean_nat_add(v_a_208_, v___x_226_);
lean_dec(v_a_208_);
v_a_207_ = v_tail_220_;
v_a_208_ = v___x_227_;
goto _start;
}
else
{
lean_dec(v_tail_220_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_k_206_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_222_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_222_);
lean_dec_ref(v___y_222_);
return _res;
}
}
else
{
lean_dec_ref(v_a_223_);
lean_dec(v_tail_220_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_k_206_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_222_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_222_);
lean_dec_ref(v___y_222_);
return _res;
}
}
}
else
{
lean_object* v___x_218_; 
lean_dec(v_a_208_);
lean_inc(v_a_216_);
lean_inc_ref(v_a_215_);
lean_inc(v_a_214_);
lean_inc_ref(v_a_213_);
lean_inc(v_a_212_);
lean_inc_ref(v_a_211_);
v___x_218_ = lean_apply_9(v_k_206_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_218_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_218_);
lean_dec_ref(v___x_218_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0(lean_object* v_a_250_, lean_object* v___x_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_k_254_, lean_object* v_tail_255_, lean_object* v_a_256_, lean_object* v_inst_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v___y_266_; lean_object* v___y_267_; lean_object* v___y_268_; lean_object* v___y_269_; lean_object* v___y_270_; lean_object* v___y_271_; lean_object* v_toCold_278_; lean_object* v_options_279_; uint8_t v_hasTrace_280_; 
v_toCold_278_ = lean_ctor_get(v___y_262_, 0);
v_options_279_ = lean_ctor_get(v_toCold_278_, 2);
v_hasTrace_280_ = lean_ctor_get_uint8(v_options_279_, sizeof(void*)*1);
if (v_hasTrace_280_ == 0)
{
lean_dec_ref(v_a_256_);
v___y_266_ = v___y_258_;
v___y_267_ = v___y_259_;
v___y_268_ = v___y_260_;
v___y_269_ = v___y_261_;
v___y_270_ = v___y_262_;
v___y_271_ = v___y_263_;
goto v___jp_265_;
}
else
{
lean_object* v_inheritedTraceOptions_281_; lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
v_inheritedTraceOptions_281_ = lean_ctor_get(v_toCold_278_, 11);
v___x_282_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_283_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_284_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_281_, v_options_279_, v___x_283_);
if (v___x_284_ == 0)
{
lean_dec_ref(v_a_256_);
v___y_266_ = v___y_258_;
v___y_267_ = v___y_259_;
v___y_268_ = v___y_260_;
v___y_269_ = v___y_261_;
v___y_270_ = v___y_262_;
v___y_271_ = v___y_263_;
goto v___jp_265_;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___y_288_; uint8_t v___y_289_; 
v___x_285_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__8, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__8_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__8);
v___x_286_ = l_Lean_MessageData_ofExpr(v_a_256_);
v___x_287_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_287_, 0, v___x_285_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___x_282_, v___x_287_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_dec(v___y_288_);
v___y_266_ = v___y_258_;
v___y_267_ = v___y_259_;
v___y_268_ = v___y_260_;
v___y_269_ = v___y_261_;
v___y_270_ = v___y_262_;
v___y_271_ = v___y_263_;
goto v___jp_265_;
}
else
{
uint8_t v_tag_290_; 
lean_dec_ref(v_inst_257_);
lean_dec(v_tail_255_);
lean_dec_ref(v_k_254_);
lean_dec(v_a_253_);
lean_dec_ref(v_a_252_);
lean_dec(v_a_250_);
v_tag_290_ = 1;
struct lean_results_1 _res = {v___y_288_, v_tag_290_};
return _res;
}
}
}
v___jp_265_:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_272_ = lean_nat_add(v_a_250_, v___x_251_);
lean_inc_ref(v_inst_257_);
v___x_273_ = lean_array_push(v_a_252_, v_inst_257_);
v___x_274_ = l_Lean_Expr_fvarId_x21(v_inst_257_);
lean_dec_ref(v_inst_257_);
v___x_275_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v___x_274_, v_a_250_, v_a_253_);
return l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg(v_k_254_, v_tail_255_, v___x_272_, v___x_273_, v___x_275_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___boxed(lean_object* v_k_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg(v_k_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v_a_301_);
lean_dec_ref(v_a_300_);
lean_dec(v_a_299_);
lean_dec_ref(v_a_298_);
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux(lean_object* v_00_u03b1_304_, lean_object* v_k_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
return l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg(v_k_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___boxed(lean_object* v_00_u03b1_319_, lean_object* v_k_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_res_332_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux(v_00_u03b1_319_, v_k_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_);
v_res_332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_332_, 0, _res.v0);
}
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_a_326_);
lean_dec_ref(v_a_325_);
return v_res_332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0(lean_object* v_cls_333_, lean_object* v_msg_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v_cls_333_, v_msg_334_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___boxed(lean_object* v_cls_344_, lean_object* v_msg_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0(v_cls_344_, v_msg_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg(uint8_t v_addHypotheses_356_, lean_object* v_xs_357_, lean_object* v_k_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
if (v_addHypotheses_356_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
lean_dec_ref(v_xs_357_);
v___x_366_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___closed__0));
v___x_367_ = lean_box(1);
lean_inc(v_a_364_);
lean_inc_ref(v_a_363_);
lean_inc(v_a_362_);
lean_inc_ref(v_a_361_);
lean_inc(v_a_360_);
lean_inc_ref(v_a_359_);
v___x_368_ = lean_apply_9(v_k_358_, v___x_366_, v___x_367_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_368_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_368_);
lean_dec_ref(v___x_368_);
return _res;
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_369_ = lean_array_to_list(v_xs_357_);
v___x_370_ = lean_unsigned_to_nat(0u);
v___x_371_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___closed__0));
v___x_372_ = lean_box(1);
return l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg(v_k_358_, v___x_369_, v___x_370_, v___x_371_, v___x_372_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg___boxed(lean_object* v_addHypotheses_375_, lean_object* v_xs_376_, lean_object* v_k_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
uint8_t v_addHypotheses_boxed_385_; lean_object* v_res_386_; 
v_addHypotheses_boxed_385_ = lean_unbox(v_addHypotheses_375_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg(v_addHypotheses_boxed_385_, v_xs_376_, v_k_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v_a_383_);
lean_dec_ref(v_a_382_);
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams(uint8_t v_addHypotheses_387_, lean_object* v_00_u03b1_388_, lean_object* v_xs_389_, lean_object* v_k_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
return l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___redArg(v_addHypotheses_387_, v_xs_389_, v_k_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___boxed(lean_object* v_addHypotheses_400_, lean_object* v_00_u03b1_401_, lean_object* v_xs_402_, lean_object* v_k_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
uint8_t v_addHypotheses_boxed_411_; lean_object* v_res_412_; 
v_addHypotheses_boxed_411_ = lean_unbox(v_addHypotheses_400_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams(v_addHypotheses_boxed_411_, v_00_u03b1_401_, v_xs_402_, v_k_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2___redArg(lean_object* v_k_413_, lean_object* v_v_414_, lean_object* v_t_415_){
_start:
{
if (!lean_is_scalar(v_t_415_))
{
lean_object* v_size_416_; lean_object* v_k_417_; lean_object* v_v_418_; lean_object* v_l_419_; lean_object* v_r_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_683_; 
v_size_416_ = lean_ctor_get(v_t_415_, 0);
v_k_417_ = lean_ctor_get(v_t_415_, 1);
v_v_418_ = lean_ctor_get(v_t_415_, 2);
v_l_419_ = lean_ctor_get(v_t_415_, 3);
v_r_420_ = lean_ctor_get(v_t_415_, 4);
v_isSharedCheck_683_ = !lean_is_exclusive(v_t_415_);
if (v_isSharedCheck_683_ == 0)
{
v___x_422_ = v_t_415_;
v_isShared_423_ = v_isSharedCheck_683_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_r_420_);
lean_inc(v_l_419_);
lean_inc(v_v_418_);
lean_inc(v_k_417_);
lean_inc(v_size_416_);
lean_dec(v_t_415_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_683_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
uint8_t v___x_424_; 
v___x_424_ = lean_nat_dec_lt(v_k_413_, v_k_417_);
if (v___x_424_ == 0)
{
uint8_t v___x_425_; 
v___x_425_ = lean_nat_dec_eq(v_k_413_, v_k_417_);
if (v___x_425_ == 0)
{
lean_object* v_impl_426_; lean_object* v___x_427_; 
lean_dec(v_size_416_);
v_impl_426_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2___redArg(v_k_413_, v_v_414_, v_r_420_);
v___x_427_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_419_))
{
lean_object* v_size_428_; lean_object* v_size_429_; lean_object* v_k_430_; lean_object* v_v_431_; lean_object* v_l_432_; lean_object* v_r_433_; lean_object* v___x_434_; lean_object* v___x_435_; uint8_t v___x_436_; 
v_size_428_ = lean_ctor_get(v_l_419_, 0);
v_size_429_ = lean_ctor_get(v_impl_426_, 0);
v_k_430_ = lean_ctor_get(v_impl_426_, 1);
v_v_431_ = lean_ctor_get(v_impl_426_, 2);
v_l_432_ = lean_ctor_get(v_impl_426_, 3);
lean_inc(v_l_432_);
v_r_433_ = lean_ctor_get(v_impl_426_, 4);
v___x_434_ = lean_unsigned_to_nat(3u);
v___x_435_ = lean_nat_mul(v___x_434_, v_size_428_);
v___x_436_ = lean_nat_dec_lt(v___x_435_, v_size_429_);
lean_dec(v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
lean_dec(v_l_432_);
v___x_437_ = lean_nat_add(v___x_427_, v_size_428_);
v___x_438_ = lean_nat_add(v___x_437_, v_size_429_);
lean_dec(v___x_437_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_impl_426_);
lean_ctor_set(v___x_422_, 0, v___x_438_);
v___x_440_ = v___x_422_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_441_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_441_, 3, v_l_419_);
lean_ctor_set(v_reuseFailAlloc_441_, 4, v_impl_426_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
else
{
lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_496_; 
lean_inc(v_r_433_);
lean_inc(v_v_431_);
lean_inc(v_k_430_);
lean_inc(v_size_429_);
v_isSharedCheck_496_ = !lean_is_exclusive(v_impl_426_);
if (v_isSharedCheck_496_ == 0)
{
lean_object* v_unused_497_; lean_object* v_unused_498_; lean_object* v_unused_499_; lean_object* v_unused_500_; lean_object* v_unused_501_; 
v_unused_497_ = lean_ctor_get(v_impl_426_, 4);
lean_dec(v_unused_497_);
v_unused_498_ = lean_ctor_get(v_impl_426_, 3);
lean_dec(v_unused_498_);
v_unused_499_ = lean_ctor_get(v_impl_426_, 2);
lean_dec(v_unused_499_);
v_unused_500_ = lean_ctor_get(v_impl_426_, 1);
lean_dec(v_unused_500_);
v_unused_501_ = lean_ctor_get(v_impl_426_, 0);
lean_dec(v_unused_501_);
v___x_443_ = v_impl_426_;
v_isShared_444_ = v_isSharedCheck_496_;
goto v_resetjp_442_;
}
else
{
lean_dec(v_impl_426_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_496_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v_size_445_; lean_object* v_k_446_; lean_object* v_v_447_; lean_object* v_l_448_; lean_object* v_r_449_; lean_object* v_size_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v_size_445_ = lean_ctor_get(v_l_432_, 0);
v_k_446_ = lean_ctor_get(v_l_432_, 1);
v_v_447_ = lean_ctor_get(v_l_432_, 2);
v_l_448_ = lean_ctor_get(v_l_432_, 3);
v_r_449_ = lean_ctor_get(v_l_432_, 4);
v_size_450_ = lean_ctor_get(v_r_433_, 0);
v___x_451_ = lean_unsigned_to_nat(2u);
v___x_452_ = lean_nat_mul(v___x_451_, v_size_450_);
v___x_453_ = lean_nat_dec_lt(v_size_445_, v___x_452_);
lean_dec(v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_481_; 
lean_inc(v_r_449_);
lean_inc(v_l_448_);
lean_inc(v_v_447_);
lean_inc(v_k_446_);
v_isSharedCheck_481_ = !lean_is_exclusive(v_l_432_);
if (v_isSharedCheck_481_ == 0)
{
lean_object* v_unused_482_; lean_object* v_unused_483_; lean_object* v_unused_484_; lean_object* v_unused_485_; lean_object* v_unused_486_; 
v_unused_482_ = lean_ctor_get(v_l_432_, 4);
lean_dec(v_unused_482_);
v_unused_483_ = lean_ctor_get(v_l_432_, 3);
lean_dec(v_unused_483_);
v_unused_484_ = lean_ctor_get(v_l_432_, 2);
lean_dec(v_unused_484_);
v_unused_485_ = lean_ctor_get(v_l_432_, 1);
lean_dec(v_unused_485_);
v_unused_486_ = lean_ctor_get(v_l_432_, 0);
lean_dec(v_unused_486_);
v___x_455_ = v_l_432_;
v_isShared_456_ = v_isSharedCheck_481_;
goto v_resetjp_454_;
}
else
{
lean_dec(v_l_432_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_481_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_471_; 
v___x_457_ = lean_nat_add(v___x_427_, v_size_428_);
v___x_458_ = lean_nat_add(v___x_457_, v_size_429_);
lean_dec(v_size_429_);
if (!lean_is_scalar(v_l_448_))
{
lean_object* v_size_479_; 
v_size_479_ = lean_ctor_get(v_l_448_, 0);
lean_inc(v_size_479_);
v___y_471_ = v_size_479_;
goto v___jp_470_;
}
else
{
lean_object* v___x_480_; 
v___x_480_ = lean_unsigned_to_nat(0u);
v___y_471_ = v___x_480_;
goto v___jp_470_;
}
v___jp_459_:
{
lean_object* v___x_463_; lean_object* v___x_465_; 
v___x_463_ = lean_nat_add(v___y_460_, v___y_462_);
lean_dec(v___y_462_);
lean_dec(v___y_460_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 4, v_r_433_);
lean_ctor_set(v___x_455_, 3, v_r_449_);
lean_ctor_set(v___x_455_, 2, v_v_431_);
lean_ctor_set(v___x_455_, 1, v_k_430_);
lean_ctor_set(v___x_455_, 0, v___x_463_);
v___x_465_ = v___x_455_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_463_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v_k_430_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v_v_431_);
lean_ctor_set(v_reuseFailAlloc_469_, 3, v_r_449_);
lean_ctor_set(v_reuseFailAlloc_469_, 4, v_r_433_);
v___x_465_ = v_reuseFailAlloc_469_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_467_; 
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 4, v___x_465_);
lean_ctor_set(v___x_443_, 3, v___y_461_);
lean_ctor_set(v___x_443_, 2, v_v_447_);
lean_ctor_set(v___x_443_, 1, v_k_446_);
lean_ctor_set(v___x_443_, 0, v___x_458_);
v___x_467_ = v___x_443_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_458_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_k_446_);
lean_ctor_set(v_reuseFailAlloc_468_, 2, v_v_447_);
lean_ctor_set(v_reuseFailAlloc_468_, 3, v___y_461_);
lean_ctor_set(v_reuseFailAlloc_468_, 4, v___x_465_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
v___jp_470_:
{
lean_object* v___x_472_; lean_object* v___x_474_; 
v___x_472_ = lean_nat_add(v___x_457_, v___y_471_);
lean_dec(v___y_471_);
lean_dec(v___x_457_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_l_448_);
lean_ctor_set(v___x_422_, 0, v___x_472_);
v___x_474_ = v___x_422_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_478_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_478_, 3, v_l_419_);
lean_ctor_set(v_reuseFailAlloc_478_, 4, v_l_448_);
v___x_474_ = v_reuseFailAlloc_478_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
lean_object* v___x_475_; 
v___x_475_ = lean_nat_add(v___x_427_, v_size_450_);
if (!lean_is_scalar(v_r_449_))
{
lean_object* v_size_476_; 
v_size_476_ = lean_ctor_get(v_r_449_, 0);
lean_inc(v_size_476_);
v___y_460_ = v___x_475_;
v___y_461_ = v___x_474_;
v___y_462_ = v_size_476_;
goto v___jp_459_;
}
else
{
lean_object* v___x_477_; 
v___x_477_ = lean_unsigned_to_nat(0u);
v___y_460_ = v___x_475_;
v___y_461_ = v___x_474_;
v___y_462_ = v___x_477_;
goto v___jp_459_;
}
}
}
}
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_491_; 
v___x_487_ = lean_nat_add(v___x_427_, v_size_428_);
v___x_488_ = lean_nat_add(v___x_487_, v_size_429_);
lean_dec(v_size_429_);
v___x_489_ = lean_nat_add(v___x_487_, v_size_445_);
lean_dec(v___x_487_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 4, v_l_432_);
lean_ctor_set(v___x_443_, 3, v_l_419_);
lean_ctor_set(v___x_443_, 2, v_v_418_);
lean_ctor_set(v___x_443_, 1, v_k_417_);
lean_ctor_set(v___x_443_, 0, v___x_489_);
v___x_491_ = v___x_443_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v___x_489_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_495_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_495_, 3, v_l_419_);
lean_ctor_set(v_reuseFailAlloc_495_, 4, v_l_432_);
v___x_491_ = v_reuseFailAlloc_495_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
lean_object* v___x_493_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_r_433_);
lean_ctor_set(v___x_422_, 3, v___x_491_);
lean_ctor_set(v___x_422_, 2, v_v_431_);
lean_ctor_set(v___x_422_, 1, v_k_430_);
lean_ctor_set(v___x_422_, 0, v___x_488_);
v___x_493_ = v___x_422_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_488_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_k_430_);
lean_ctor_set(v_reuseFailAlloc_494_, 2, v_v_431_);
lean_ctor_set(v_reuseFailAlloc_494_, 3, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_494_, 4, v_r_433_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
}
}
}
else
{
lean_object* v_l_502_; 
v_l_502_ = lean_ctor_get(v_impl_426_, 3);
lean_inc(v_l_502_);
if (!lean_is_scalar(v_l_502_))
{
lean_object* v_r_503_; lean_object* v_k_504_; lean_object* v_v_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_528_; 
v_r_503_ = lean_ctor_get(v_impl_426_, 4);
v_k_504_ = lean_ctor_get(v_impl_426_, 1);
v_v_505_ = lean_ctor_get(v_impl_426_, 2);
v_isSharedCheck_528_ = !lean_is_exclusive(v_impl_426_);
if (v_isSharedCheck_528_ == 0)
{
lean_object* v_unused_529_; lean_object* v_unused_530_; 
v_unused_529_ = lean_ctor_get(v_impl_426_, 3);
lean_dec(v_unused_529_);
v_unused_530_ = lean_ctor_get(v_impl_426_, 0);
lean_dec(v_unused_530_);
v___x_507_ = v_impl_426_;
v_isShared_508_ = v_isSharedCheck_528_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_r_503_);
lean_inc(v_v_505_);
lean_inc(v_k_504_);
lean_dec(v_impl_426_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_528_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v_k_509_; lean_object* v_v_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_524_; 
v_k_509_ = lean_ctor_get(v_l_502_, 1);
v_v_510_ = lean_ctor_get(v_l_502_, 2);
v_isSharedCheck_524_ = !lean_is_exclusive(v_l_502_);
if (v_isSharedCheck_524_ == 0)
{
lean_object* v_unused_525_; lean_object* v_unused_526_; lean_object* v_unused_527_; 
v_unused_525_ = lean_ctor_get(v_l_502_, 4);
lean_dec(v_unused_525_);
v_unused_526_ = lean_ctor_get(v_l_502_, 3);
lean_dec(v_unused_526_);
v_unused_527_ = lean_ctor_get(v_l_502_, 0);
lean_dec(v_unused_527_);
v___x_512_ = v_l_502_;
v_isShared_513_ = v_isSharedCheck_524_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_v_510_);
lean_inc(v_k_509_);
lean_dec(v_l_502_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_524_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_503_, 2);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 4, v_r_503_);
lean_ctor_set(v___x_512_, 3, v_r_503_);
lean_ctor_set(v___x_512_, 2, v_v_418_);
lean_ctor_set(v___x_512_, 1, v_k_417_);
lean_ctor_set(v___x_512_, 0, v___x_427_);
v___x_516_ = v___x_512_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_523_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_523_, 3, v_r_503_);
lean_ctor_set(v_reuseFailAlloc_523_, 4, v_r_503_);
v___x_516_ = v_reuseFailAlloc_523_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
lean_object* v___x_518_; 
lean_inc(v_r_503_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 3, v_r_503_);
lean_ctor_set(v___x_507_, 0, v___x_427_);
v___x_518_ = v___x_507_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_k_504_);
lean_ctor_set(v_reuseFailAlloc_522_, 2, v_v_505_);
lean_ctor_set(v_reuseFailAlloc_522_, 3, v_r_503_);
lean_ctor_set(v_reuseFailAlloc_522_, 4, v_r_503_);
v___x_518_ = v_reuseFailAlloc_522_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_520_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v___x_518_);
lean_ctor_set(v___x_422_, 3, v___x_516_);
lean_ctor_set(v___x_422_, 2, v_v_510_);
lean_ctor_set(v___x_422_, 1, v_k_509_);
lean_ctor_set(v___x_422_, 0, v___x_514_);
v___x_520_ = v___x_422_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_k_509_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v_v_510_);
lean_ctor_set(v_reuseFailAlloc_521_, 3, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_521_, 4, v___x_518_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
}
}
}
}
else
{
lean_object* v_r_531_; 
v_r_531_ = lean_ctor_get(v_impl_426_, 4);
lean_inc(v_r_531_);
if (!lean_is_scalar(v_r_531_))
{
lean_object* v_k_532_; lean_object* v_v_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_544_; 
v_k_532_ = lean_ctor_get(v_impl_426_, 1);
v_v_533_ = lean_ctor_get(v_impl_426_, 2);
v_isSharedCheck_544_ = !lean_is_exclusive(v_impl_426_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; lean_object* v_unused_546_; lean_object* v_unused_547_; 
v_unused_545_ = lean_ctor_get(v_impl_426_, 4);
lean_dec(v_unused_545_);
v_unused_546_ = lean_ctor_get(v_impl_426_, 3);
lean_dec(v_unused_546_);
v_unused_547_ = lean_ctor_get(v_impl_426_, 0);
lean_dec(v_unused_547_);
v___x_535_ = v_impl_426_;
v_isShared_536_ = v_isSharedCheck_544_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_v_533_);
lean_inc(v_k_532_);
lean_dec(v_impl_426_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_544_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_537_ = lean_unsigned_to_nat(3u);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 4, v_l_502_);
lean_ctor_set(v___x_535_, 2, v_v_418_);
lean_ctor_set(v___x_535_, 1, v_k_417_);
lean_ctor_set(v___x_535_, 0, v___x_427_);
v___x_539_ = v___x_535_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_543_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_543_, 3, v_l_502_);
lean_ctor_set(v_reuseFailAlloc_543_, 4, v_l_502_);
v___x_539_ = v_reuseFailAlloc_543_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
lean_object* v___x_541_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_r_531_);
lean_ctor_set(v___x_422_, 3, v___x_539_);
lean_ctor_set(v___x_422_, 2, v_v_533_);
lean_ctor_set(v___x_422_, 1, v_k_532_);
lean_ctor_set(v___x_422_, 0, v___x_537_);
v___x_541_ = v___x_422_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_537_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_k_532_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_v_533_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v_r_531_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
else
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = lean_unsigned_to_nat(2u);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_impl_426_);
lean_ctor_set(v___x_422_, 3, v_r_531_);
lean_ctor_set(v___x_422_, 0, v___x_548_);
v___x_550_ = v___x_422_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v_r_531_);
lean_ctor_set(v_reuseFailAlloc_551_, 4, v_impl_426_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
}
else
{
lean_object* v___x_553_; 
lean_dec(v_v_418_);
lean_dec(v_k_417_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 2, v_v_414_);
lean_ctor_set(v___x_422_, 1, v_k_413_);
v___x_553_ = v___x_422_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_size_416_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_k_413_);
lean_ctor_set(v_reuseFailAlloc_554_, 2, v_v_414_);
lean_ctor_set(v_reuseFailAlloc_554_, 3, v_l_419_);
lean_ctor_set(v_reuseFailAlloc_554_, 4, v_r_420_);
v___x_553_ = v_reuseFailAlloc_554_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
return v___x_553_;
}
}
}
else
{
lean_object* v_impl_555_; lean_object* v___x_556_; 
lean_dec(v_size_416_);
v_impl_555_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2___redArg(v_k_413_, v_v_414_, v_l_419_);
v___x_556_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_420_))
{
lean_object* v_size_557_; lean_object* v_size_558_; lean_object* v_k_559_; lean_object* v_v_560_; lean_object* v_l_561_; lean_object* v_r_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v_size_557_ = lean_ctor_get(v_r_420_, 0);
v_size_558_ = lean_ctor_get(v_impl_555_, 0);
v_k_559_ = lean_ctor_get(v_impl_555_, 1);
v_v_560_ = lean_ctor_get(v_impl_555_, 2);
v_l_561_ = lean_ctor_get(v_impl_555_, 3);
v_r_562_ = lean_ctor_get(v_impl_555_, 4);
lean_inc(v_r_562_);
v___x_563_ = lean_unsigned_to_nat(3u);
v___x_564_ = lean_nat_mul(v___x_563_, v_size_557_);
v___x_565_ = lean_nat_dec_lt(v___x_564_, v_size_558_);
lean_dec(v___x_564_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
lean_dec(v_r_562_);
v___x_566_ = lean_nat_add(v___x_556_, v_size_558_);
v___x_567_ = lean_nat_add(v___x_566_, v_size_557_);
lean_dec(v___x_566_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 3, v_impl_555_);
lean_ctor_set(v___x_422_, 0, v___x_567_);
v___x_569_ = v___x_422_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_impl_555_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_r_420_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
else
{
lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_627_; 
lean_inc(v_l_561_);
lean_inc(v_v_560_);
lean_inc(v_k_559_);
lean_inc(v_size_558_);
v_isSharedCheck_627_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_627_ == 0)
{
lean_object* v_unused_628_; lean_object* v_unused_629_; lean_object* v_unused_630_; lean_object* v_unused_631_; lean_object* v_unused_632_; 
v_unused_628_ = lean_ctor_get(v_impl_555_, 4);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_629_);
v_unused_630_ = lean_ctor_get(v_impl_555_, 2);
lean_dec(v_unused_630_);
v_unused_631_ = lean_ctor_get(v_impl_555_, 1);
lean_dec(v_unused_631_);
v_unused_632_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_632_);
v___x_572_ = v_impl_555_;
v_isShared_573_ = v_isSharedCheck_627_;
goto v_resetjp_571_;
}
else
{
lean_dec(v_impl_555_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_627_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v_size_574_; lean_object* v_size_575_; lean_object* v_k_576_; lean_object* v_v_577_; lean_object* v_l_578_; lean_object* v_r_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_size_574_ = lean_ctor_get(v_l_561_, 0);
v_size_575_ = lean_ctor_get(v_r_562_, 0);
v_k_576_ = lean_ctor_get(v_r_562_, 1);
v_v_577_ = lean_ctor_get(v_r_562_, 2);
v_l_578_ = lean_ctor_get(v_r_562_, 3);
v_r_579_ = lean_ctor_get(v_r_562_, 4);
v___x_580_ = lean_unsigned_to_nat(2u);
v___x_581_ = lean_nat_mul(v___x_580_, v_size_574_);
v___x_582_ = lean_nat_dec_lt(v_size_575_, v___x_581_);
lean_dec(v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_611_; 
lean_inc(v_r_579_);
lean_inc(v_l_578_);
lean_inc(v_v_577_);
lean_inc(v_k_576_);
v_isSharedCheck_611_ = !lean_is_exclusive(v_r_562_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; lean_object* v_unused_613_; lean_object* v_unused_614_; lean_object* v_unused_615_; lean_object* v_unused_616_; 
v_unused_612_ = lean_ctor_get(v_r_562_, 4);
lean_dec(v_unused_612_);
v_unused_613_ = lean_ctor_get(v_r_562_, 3);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_r_562_, 2);
lean_dec(v_unused_614_);
v_unused_615_ = lean_ctor_get(v_r_562_, 1);
lean_dec(v_unused_615_);
v_unused_616_ = lean_ctor_get(v_r_562_, 0);
lean_dec(v_unused_616_);
v___x_584_ = v_r_562_;
v_isShared_585_ = v_isSharedCheck_611_;
goto v_resetjp_583_;
}
else
{
lean_dec(v_r_562_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_611_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___x_599_; lean_object* v___y_601_; 
v___x_586_ = lean_nat_add(v___x_556_, v_size_558_);
lean_dec(v_size_558_);
v___x_587_ = lean_nat_add(v___x_586_, v_size_557_);
lean_dec(v___x_586_);
v___x_599_ = lean_nat_add(v___x_556_, v_size_574_);
if (!lean_is_scalar(v_l_578_))
{
lean_object* v_size_609_; 
v_size_609_ = lean_ctor_get(v_l_578_, 0);
lean_inc(v_size_609_);
v___y_601_ = v_size_609_;
goto v___jp_600_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_unsigned_to_nat(0u);
v___y_601_ = v___x_610_;
goto v___jp_600_;
}
v___jp_588_:
{
lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_592_ = lean_nat_add(v___y_590_, v___y_591_);
lean_dec(v___y_591_);
lean_dec(v___y_590_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 4, v_r_420_);
lean_ctor_set(v___x_584_, 3, v_r_579_);
lean_ctor_set(v___x_584_, 2, v_v_418_);
lean_ctor_set(v___x_584_, 1, v_k_417_);
lean_ctor_set(v___x_584_, 0, v___x_592_);
v___x_594_ = v___x_584_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_598_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_598_, 3, v_r_579_);
lean_ctor_set(v_reuseFailAlloc_598_, 4, v_r_420_);
v___x_594_ = v_reuseFailAlloc_598_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v___x_596_; 
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v___x_594_);
lean_ctor_set(v___x_572_, 3, v___y_589_);
lean_ctor_set(v___x_572_, 2, v_v_577_);
lean_ctor_set(v___x_572_, 1, v_k_576_);
lean_ctor_set(v___x_572_, 0, v___x_587_);
v___x_596_ = v___x_572_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_k_576_);
lean_ctor_set(v_reuseFailAlloc_597_, 2, v_v_577_);
lean_ctor_set(v_reuseFailAlloc_597_, 3, v___y_589_);
lean_ctor_set(v_reuseFailAlloc_597_, 4, v___x_594_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
v___jp_600_:
{
lean_object* v___x_602_; lean_object* v___x_604_; 
v___x_602_ = lean_nat_add(v___x_599_, v___y_601_);
lean_dec(v___y_601_);
lean_dec(v___x_599_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_l_578_);
lean_ctor_set(v___x_422_, 3, v_l_561_);
lean_ctor_set(v___x_422_, 2, v_v_560_);
lean_ctor_set(v___x_422_, 1, v_k_559_);
lean_ctor_set(v___x_422_, 0, v___x_602_);
v___x_604_ = v___x_422_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v_l_578_);
v___x_604_ = v_reuseFailAlloc_608_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_605_; 
v___x_605_ = lean_nat_add(v___x_556_, v_size_557_);
if (!lean_is_scalar(v_r_579_))
{
lean_object* v_size_606_; 
v_size_606_ = lean_ctor_get(v_r_579_, 0);
lean_inc(v_size_606_);
v___y_589_ = v___x_604_;
v___y_590_ = v___x_605_;
v___y_591_ = v_size_606_;
goto v___jp_588_;
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_unsigned_to_nat(0u);
v___y_589_ = v___x_604_;
v___y_590_ = v___x_605_;
v___y_591_ = v___x_607_;
goto v___jp_588_;
}
}
}
}
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_622_; 
v___x_617_ = lean_nat_add(v___x_556_, v_size_558_);
lean_dec(v_size_558_);
v___x_618_ = lean_nat_add(v___x_617_, v_size_557_);
lean_dec(v___x_617_);
v___x_619_ = lean_nat_add(v___x_556_, v_size_557_);
v___x_620_ = lean_nat_add(v___x_619_, v_size_575_);
lean_dec(v___x_619_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v_r_420_);
lean_ctor_set(v___x_572_, 3, v_r_562_);
lean_ctor_set(v___x_572_, 2, v_v_418_);
lean_ctor_set(v___x_572_, 1, v_k_417_);
lean_ctor_set(v___x_572_, 0, v___x_620_);
v___x_622_ = v___x_572_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___x_620_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_626_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_626_, 3, v_r_562_);
lean_ctor_set(v_reuseFailAlloc_626_, 4, v_r_420_);
v___x_622_ = v_reuseFailAlloc_626_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
lean_object* v___x_624_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v___x_622_);
lean_ctor_set(v___x_422_, 3, v_l_561_);
lean_ctor_set(v___x_422_, 2, v_v_560_);
lean_ctor_set(v___x_422_, 1, v_k_559_);
lean_ctor_set(v___x_422_, 0, v___x_618_);
v___x_624_ = v___x_422_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_625_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_625_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_625_, 4, v___x_622_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
}
}
}
}
else
{
lean_object* v_l_633_; 
v_l_633_ = lean_ctor_get(v_impl_555_, 3);
if (!lean_is_scalar(v_l_633_))
{
lean_object* v_r_634_; lean_object* v_k_635_; lean_object* v_v_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_647_; 
lean_inc_ref(v_l_633_);
v_r_634_ = lean_ctor_get(v_impl_555_, 4);
v_k_635_ = lean_ctor_get(v_impl_555_, 1);
v_v_636_ = lean_ctor_get(v_impl_555_, 2);
v_isSharedCheck_647_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; lean_object* v_unused_649_; 
v_unused_648_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_648_);
v_unused_649_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_649_);
v___x_638_ = v_impl_555_;
v_isShared_639_ = v_isSharedCheck_647_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_r_634_);
lean_inc(v_v_636_);
lean_inc(v_k_635_);
lean_dec(v_impl_555_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_647_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; lean_object* v___x_642_; 
v___x_640_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_634_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 3, v_r_634_);
lean_ctor_set(v___x_638_, 2, v_v_418_);
lean_ctor_set(v___x_638_, 1, v_k_417_);
lean_ctor_set(v___x_638_, 0, v___x_556_);
v___x_642_ = v___x_638_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_646_, 3, v_r_634_);
lean_ctor_set(v_reuseFailAlloc_646_, 4, v_r_634_);
v___x_642_ = v_reuseFailAlloc_646_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
lean_object* v___x_644_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v___x_642_);
lean_ctor_set(v___x_422_, 3, v_l_633_);
lean_ctor_set(v___x_422_, 2, v_v_636_);
lean_ctor_set(v___x_422_, 1, v_k_635_);
lean_ctor_set(v___x_422_, 0, v___x_640_);
v___x_644_ = v___x_422_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_k_635_);
lean_ctor_set(v_reuseFailAlloc_645_, 2, v_v_636_);
lean_ctor_set(v_reuseFailAlloc_645_, 3, v_l_633_);
lean_ctor_set(v_reuseFailAlloc_645_, 4, v___x_642_);
v___x_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
return v___x_644_;
}
}
}
}
else
{
lean_object* v_r_650_; 
v_r_650_ = lean_ctor_get(v_impl_555_, 4);
lean_inc(v_r_650_);
if (!lean_is_scalar(v_r_650_))
{
lean_object* v_k_651_; lean_object* v_v_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_675_; 
lean_inc(v_l_633_);
v_k_651_ = lean_ctor_get(v_impl_555_, 1);
v_v_652_ = lean_ctor_get(v_impl_555_, 2);
v_isSharedCheck_675_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_675_ == 0)
{
lean_object* v_unused_676_; lean_object* v_unused_677_; lean_object* v_unused_678_; 
v_unused_676_ = lean_ctor_get(v_impl_555_, 4);
lean_dec(v_unused_676_);
v_unused_677_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_677_);
v_unused_678_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_678_);
v___x_654_ = v_impl_555_;
v_isShared_655_ = v_isSharedCheck_675_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_v_652_);
lean_inc(v_k_651_);
lean_dec(v_impl_555_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_675_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v_k_656_; lean_object* v_v_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_671_; 
v_k_656_ = lean_ctor_get(v_r_650_, 1);
v_v_657_ = lean_ctor_get(v_r_650_, 2);
v_isSharedCheck_671_ = !lean_is_exclusive(v_r_650_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; lean_object* v_unused_673_; lean_object* v_unused_674_; 
v_unused_672_ = lean_ctor_get(v_r_650_, 4);
lean_dec(v_unused_672_);
v_unused_673_ = lean_ctor_get(v_r_650_, 3);
lean_dec(v_unused_673_);
v_unused_674_ = lean_ctor_get(v_r_650_, 0);
lean_dec(v_unused_674_);
v___x_659_ = v_r_650_;
v_isShared_660_ = v_isSharedCheck_671_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_v_657_);
lean_inc(v_k_656_);
lean_dec(v_r_650_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_671_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; lean_object* v___x_663_; 
v___x_661_ = lean_unsigned_to_nat(3u);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 4, v_l_633_);
lean_ctor_set(v___x_659_, 3, v_l_633_);
lean_ctor_set(v___x_659_, 2, v_v_652_);
lean_ctor_set(v___x_659_, 1, v_k_651_);
lean_ctor_set(v___x_659_, 0, v___x_556_);
v___x_663_ = v___x_659_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_k_651_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v_v_652_);
lean_ctor_set(v_reuseFailAlloc_670_, 3, v_l_633_);
lean_ctor_set(v_reuseFailAlloc_670_, 4, v_l_633_);
v___x_663_ = v_reuseFailAlloc_670_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
lean_object* v___x_665_; 
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 4, v_l_633_);
lean_ctor_set(v___x_654_, 2, v_v_418_);
lean_ctor_set(v___x_654_, 1, v_k_417_);
lean_ctor_set(v___x_654_, 0, v___x_556_);
v___x_665_ = v___x_654_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_669_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_669_, 3, v_l_633_);
lean_ctor_set(v_reuseFailAlloc_669_, 4, v_l_633_);
v___x_665_ = v_reuseFailAlloc_669_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
lean_object* v___x_667_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v___x_665_);
lean_ctor_set(v___x_422_, 3, v___x_663_);
lean_ctor_set(v___x_422_, 2, v_v_657_);
lean_ctor_set(v___x_422_, 1, v_k_656_);
lean_ctor_set(v___x_422_, 0, v___x_661_);
v___x_667_ = v___x_422_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_661_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_k_656_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_v_657_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v___x_665_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
}
}
else
{
lean_object* v___x_679_; lean_object* v___x_681_; 
v___x_679_ = lean_unsigned_to_nat(2u);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 4, v_r_650_);
lean_ctor_set(v___x_422_, 3, v_impl_555_);
lean_ctor_set(v___x_422_, 0, v___x_679_);
v___x_681_ = v___x_422_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_679_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v_impl_555_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v_r_650_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_684_ = lean_unsigned_to_nat(1u);
v___x_685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
lean_ctor_set(v___x_685_, 1, v_k_413_);
lean_ctor_set(v___x_685_, 2, v_v_414_);
lean_ctor_set(v___x_685_, 3, v_t_415_);
lean_ctor_set(v___x_685_, 4, v_t_415_);
return v___x_685_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg(lean_object* v_t_686_, lean_object* v_k_687_){
_start:
{
if (!lean_is_scalar(v_t_686_))
{
lean_object* v_k_688_; lean_object* v_v_689_; lean_object* v_l_690_; lean_object* v_r_691_; uint8_t v___x_692_; 
v_k_688_ = lean_ctor_get(v_t_686_, 1);
v_v_689_ = lean_ctor_get(v_t_686_, 2);
v_l_690_ = lean_ctor_get(v_t_686_, 3);
v_r_691_ = lean_ctor_get(v_t_686_, 4);
v___x_692_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_687_, v_k_688_);
switch(v___x_692_)
{
case 0:
{
v_t_686_ = v_l_690_;
goto _start;
}
case 1:
{
lean_object* v___x_694_; 
lean_inc(v_v_689_);
v___x_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_694_, 0, v_v_689_);
return v___x_694_;
}
case 2:
{
v_t_686_ = v_r_691_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_696_; 
v___x_696_ = lean_box(0);
return v___x_696_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg___boxed(lean_object* v_t_697_, lean_object* v_k_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg(v_t_697_, v_k_698_);
lean_dec(v_k_698_);
lean_dec(v_t_697_);
return v_res_699_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg(lean_object* v_k_700_, lean_object* v_t_701_){
_start:
{
if (!lean_is_scalar(v_t_701_))
{
lean_object* v_k_702_; lean_object* v_l_703_; lean_object* v_r_704_; uint8_t v___x_705_; 
v_k_702_ = lean_ctor_get(v_t_701_, 1);
v_l_703_ = lean_ctor_get(v_t_701_, 3);
v_r_704_ = lean_ctor_get(v_t_701_, 4);
v___x_705_ = lean_nat_dec_lt(v_k_700_, v_k_702_);
if (v___x_705_ == 0)
{
uint8_t v___x_706_; 
v___x_706_ = lean_nat_dec_eq(v_k_700_, v_k_702_);
if (v___x_706_ == 0)
{
v_t_701_ = v_r_704_;
goto _start;
}
else
{
return v___x_706_;
}
}
else
{
v_t_701_ = v_l_703_;
goto _start;
}
}
else
{
uint8_t v___x_709_; 
v___x_709_ = 0;
return v___x_709_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg___boxed(lean_object* v_k_710_, lean_object* v_t_711_){
_start:
{
uint8_t v_res_712_; lean_object* v_r_713_; 
v_res_712_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg(v_k_710_, v_t_711_);
lean_dec(v_t_711_);
lean_dec(v_k_710_);
v_r_713_ = lean_box(v_res_712_);
return v_r_713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__0(lean_object* v_localInst2Index_714_, lean_object* v_e_715_, lean_object* v___y_716_){
_start:
{
lean_object* v_fvarId_718_; lean_object* v___x_719_; 
v_fvarId_718_ = l_Lean_Expr_fvarId_x21(v_e_715_);
v___x_719_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg(v_localInst2Index_714_, v_fvarId_718_);
lean_dec(v_fvarId_718_);
if (!lean_is_scalar(v___x_719_))
{
lean_object* v_val_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___y_725_; uint8_t v___x_727_; 
v_val_721_ = lean_ctor_get(v___x_719_, 0);
lean_inc(v_val_721_);
lean_dec_ref_known(v___x_719_, 1);
v___x_722_ = lean_st_ref_take(v___y_716_);
v___x_723_ = lean_box(0);
v___x_727_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg(v_val_721_, v___x_722_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; 
v___x_728_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2___redArg(v_val_721_, v___x_723_, v___x_722_);
v___y_725_ = v___x_728_;
goto v___jp_724_;
}
else
{
lean_dec(v_val_721_);
v___y_725_ = v___x_722_;
goto v___jp_724_;
}
v___jp_724_:
{
lean_object* v___x_726_; 
v___x_726_ = lean_st_ref_put(v___y_716_, v___y_725_);
return v___x_723_;
}
}
else
{
lean_object* v___x_720_; 
v___x_720_ = lean_box(0);
return v___x_720_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__0___boxed(lean_object* v_localInst2Index_729_, lean_object* v_e_730_, lean_object* v___y_731_, lean_object* v___y_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__0(v_localInst2Index_729_, v_e_730_, v___y_731_);
lean_dec(v___y_731_);
lean_dec_ref(v_e_730_);
lean_dec(v_localInst2Index_729_);
return v_res_733_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg(lean_object* v_a_734_, lean_object* v_x_735_){
_start:
{
if (!lean_is_scalar(v_x_735_))
{
lean_object* v_key_737_; lean_object* v_tail_738_; uint8_t v___x_739_; 
v_key_737_ = lean_ctor_get(v_x_735_, 0);
v_tail_738_ = lean_ctor_get(v_x_735_, 2);
v___x_739_ = lean_expr_eqv(v_key_737_, v_a_734_);
if (v___x_739_ == 0)
{
v_x_735_ = v_tail_738_;
goto _start;
}
else
{
return v___x_739_;
}
}
else
{
uint8_t v___x_736_; 
v___x_736_ = 0;
return v___x_736_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_a_741_, lean_object* v_x_742_){
_start:
{
uint8_t v_res_743_; lean_object* v_r_744_; 
v_res_743_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg(v_a_741_, v_x_742_);
lean_dec(v_x_742_);
lean_dec_ref(v_a_741_);
v_r_744_ = lean_box(v_res_743_);
return v_r_744_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10_spec__11___redArg(lean_object* v_x_745_, lean_object* v_x_746_){
_start:
{
if (!lean_is_scalar(v_x_746_))
{
lean_object* v_key_747_; lean_object* v_value_748_; lean_object* v_tail_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_772_; 
v_key_747_ = lean_ctor_get(v_x_746_, 0);
v_value_748_ = lean_ctor_get(v_x_746_, 1);
v_tail_749_ = lean_ctor_get(v_x_746_, 2);
v_isSharedCheck_772_ = !lean_is_exclusive(v_x_746_);
if (v_isSharedCheck_772_ == 0)
{
v___x_751_ = v_x_746_;
v_isShared_752_ = v_isSharedCheck_772_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_tail_749_);
lean_inc(v_value_748_);
lean_inc(v_key_747_);
lean_dec(v_x_746_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_772_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_753_; uint64_t v___x_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v_fold_757_; uint64_t v___x_758_; uint64_t v___x_759_; uint64_t v___x_760_; size_t v___x_761_; size_t v___x_762_; size_t v___x_763_; size_t v___x_764_; size_t v___x_765_; lean_object* v___x_766_; lean_object* v___x_768_; 
v___x_753_ = lean_array_get_size(v_x_745_);
v___x_754_ = l_Lean_Expr_hash(v_key_747_);
v___x_755_ = 32ULL;
v___x_756_ = lean_uint64_shift_right(v___x_754_, v___x_755_);
v_fold_757_ = lean_uint64_xor(v___x_754_, v___x_756_);
v___x_758_ = 16ULL;
v___x_759_ = lean_uint64_shift_right(v_fold_757_, v___x_758_);
v___x_760_ = lean_uint64_xor(v_fold_757_, v___x_759_);
v___x_761_ = lean_uint64_to_usize(v___x_760_);
v___x_762_ = lean_usize_of_nat(v___x_753_);
v___x_763_ = ((size_t)1ULL);
v___x_764_ = lean_usize_sub(v___x_762_, v___x_763_);
v___x_765_ = lean_usize_land(v___x_761_, v___x_764_);
v___x_766_ = lean_array_uget_borrowed(v_x_745_, v___x_765_);
lean_inc(v___x_766_);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 2, v___x_766_);
v___x_768_ = v___x_751_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_key_747_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_value_748_);
lean_ctor_set(v_reuseFailAlloc_771_, 2, v___x_766_);
v___x_768_ = v_reuseFailAlloc_771_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
lean_object* v___x_769_; 
v___x_769_ = lean_array_uset(v_x_745_, v___x_765_, v___x_768_);
v_x_745_ = v___x_769_;
v_x_746_ = v_tail_749_;
goto _start;
}
}
}
else
{
return v_x_745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10___redArg(lean_object* v_i_773_, lean_object* v_source_774_, lean_object* v_target_775_){
_start:
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = lean_array_get_size(v_source_774_);
v___x_777_ = lean_nat_dec_lt(v_i_773_, v___x_776_);
if (v___x_777_ == 0)
{
lean_dec_ref(v_source_774_);
lean_dec(v_i_773_);
return v_target_775_;
}
else
{
lean_object* v_xs_778_; lean_object* v_es_779_; lean_object* v___x_780_; lean_object* v_source_781_; lean_object* v_target_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v_xs_778_ = lean_ensure_exclusive_array(v_source_774_);
v_es_779_ = lean_array_fget_borrowed(v_xs_778_, v_i_773_);
v___x_780_ = lean_box(0);
v_source_781_ = lean_array_fset_exclusive_no_dec(v_xs_778_, v_i_773_, v___x_780_);
v_target_782_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10_spec__11___redArg(v_target_775_, v_es_779_);
v___x_783_ = lean_unsigned_to_nat(1u);
v___x_784_ = lean_nat_add(v_i_773_, v___x_783_);
lean_dec(v_i_773_);
v_i_773_ = v___x_784_;
v_source_774_ = v_source_781_;
v_target_775_ = v_target_782_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9___redArg(lean_object* v_data_786_){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v_nbuckets_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_787_ = lean_array_get_size(v_data_786_);
v___x_788_ = lean_unsigned_to_nat(2u);
v_nbuckets_789_ = lean_nat_mul(v___x_787_, v___x_788_);
v___x_790_ = lean_unsigned_to_nat(0u);
v___x_791_ = lean_box(0);
v___x_792_ = lean_mk_array(v_nbuckets_789_, v___x_791_);
v___x_793_ = lean_array_propagate_mark(v_data_786_, v___x_792_);
v___x_794_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10___redArg(v___x_790_, v_data_786_, v___x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7___redArg(lean_object* v_m_795_, lean_object* v_a_796_, lean_object* v_b_797_){
_start:
{
lean_object* v_size_798_; lean_object* v_buckets_799_; lean_object* v___x_800_; uint64_t v___x_801_; uint64_t v___x_802_; uint64_t v___x_803_; uint64_t v_fold_804_; uint64_t v___x_805_; uint64_t v___x_806_; uint64_t v___x_807_; size_t v___x_808_; size_t v___x_809_; size_t v___x_810_; size_t v___x_811_; size_t v___x_812_; lean_object* v_bkt_813_; uint8_t v___x_814_; 
v_size_798_ = lean_ctor_get(v_m_795_, 0);
v_buckets_799_ = lean_ctor_get(v_m_795_, 1);
v___x_800_ = lean_array_get_size(v_buckets_799_);
v___x_801_ = l_Lean_Expr_hash(v_a_796_);
v___x_802_ = 32ULL;
v___x_803_ = lean_uint64_shift_right(v___x_801_, v___x_802_);
v_fold_804_ = lean_uint64_xor(v___x_801_, v___x_803_);
v___x_805_ = 16ULL;
v___x_806_ = lean_uint64_shift_right(v_fold_804_, v___x_805_);
v___x_807_ = lean_uint64_xor(v_fold_804_, v___x_806_);
v___x_808_ = lean_uint64_to_usize(v___x_807_);
v___x_809_ = lean_usize_of_nat(v___x_800_);
v___x_810_ = ((size_t)1ULL);
v___x_811_ = lean_usize_sub(v___x_809_, v___x_810_);
v___x_812_ = lean_usize_land(v___x_808_, v___x_811_);
v_bkt_813_ = lean_array_uget_borrowed(v_buckets_799_, v___x_812_);
v___x_814_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg(v_a_796_, v_bkt_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_835_; 
lean_inc_ref(v_buckets_799_);
lean_inc(v_size_798_);
v_isSharedCheck_835_ = !lean_is_exclusive(v_m_795_);
if (v_isSharedCheck_835_ == 0)
{
lean_object* v_unused_836_; lean_object* v_unused_837_; 
v_unused_836_ = lean_ctor_get(v_m_795_, 1);
lean_dec(v_unused_836_);
v_unused_837_ = lean_ctor_get(v_m_795_, 0);
lean_dec(v_unused_837_);
v___x_816_ = v_m_795_;
v_isShared_817_ = v_isSharedCheck_835_;
goto v_resetjp_815_;
}
else
{
lean_dec(v_m_795_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_835_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_818_; lean_object* v_size_x27_819_; lean_object* v___x_820_; lean_object* v_buckets_x27_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_818_ = lean_unsigned_to_nat(1u);
v_size_x27_819_ = lean_nat_add(v_size_798_, v___x_818_);
lean_dec(v_size_798_);
lean_inc(v_bkt_813_);
v___x_820_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_820_, 0, v_a_796_);
lean_ctor_set(v___x_820_, 1, v_b_797_);
lean_ctor_set(v___x_820_, 2, v_bkt_813_);
v_buckets_x27_821_ = lean_array_uset(v_buckets_799_, v___x_812_, v___x_820_);
v___x_822_ = lean_unsigned_to_nat(4u);
v___x_823_ = lean_nat_mul(v_size_x27_819_, v___x_822_);
v___x_824_ = lean_unsigned_to_nat(3u);
v___x_825_ = lean_nat_div(v___x_823_, v___x_824_);
lean_dec(v___x_823_);
v___x_826_ = lean_array_get_size(v_buckets_x27_821_);
v___x_827_ = lean_nat_dec_le(v___x_825_, v___x_826_);
lean_dec(v___x_825_);
if (v___x_827_ == 0)
{
lean_object* v_val_828_; lean_object* v___x_830_; 
v_val_828_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9___redArg(v_buckets_x27_821_);
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 1, v_val_828_);
lean_ctor_set(v___x_816_, 0, v_size_x27_819_);
v___x_830_ = v___x_816_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_size_x27_819_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v_val_828_);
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
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 1, v_buckets_x27_821_);
lean_ctor_set(v___x_816_, 0, v_size_x27_819_);
v___x_833_ = v___x_816_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_size_x27_819_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_buckets_x27_821_);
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
lean_dec(v_b_797_);
lean_dec_ref(v_a_796_);
return v_m_795_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg(lean_object* v_m_838_, lean_object* v_a_839_){
_start:
{
lean_object* v_buckets_840_; lean_object* v___x_841_; uint64_t v___x_842_; uint64_t v___x_843_; uint64_t v___x_844_; uint64_t v_fold_845_; uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v___x_848_; size_t v___x_849_; size_t v___x_850_; size_t v___x_851_; size_t v___x_852_; size_t v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; 
v_buckets_840_ = lean_ctor_get(v_m_838_, 1);
v___x_841_ = lean_array_get_size(v_buckets_840_);
v___x_842_ = l_Lean_Expr_hash(v_a_839_);
v___x_843_ = 32ULL;
v___x_844_ = lean_uint64_shift_right(v___x_842_, v___x_843_);
v_fold_845_ = lean_uint64_xor(v___x_842_, v___x_844_);
v___x_846_ = 16ULL;
v___x_847_ = lean_uint64_shift_right(v_fold_845_, v___x_846_);
v___x_848_ = lean_uint64_xor(v_fold_845_, v___x_847_);
v___x_849_ = lean_uint64_to_usize(v___x_848_);
v___x_850_ = lean_usize_of_nat(v___x_841_);
v___x_851_ = ((size_t)1ULL);
v___x_852_ = lean_usize_sub(v___x_850_, v___x_851_);
v___x_853_ = lean_usize_land(v___x_849_, v___x_852_);
v___x_854_ = lean_array_uget_borrowed(v_buckets_840_, v___x_853_);
v___x_855_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg(v_a_839_, v___x_854_);
return v___x_855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg___boxed(lean_object* v_m_856_, lean_object* v_a_857_){
_start:
{
uint8_t v_res_858_; lean_object* v_r_859_; 
v_res_858_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg(v_m_856_, v_a_857_);
lean_dec_ref(v_a_857_);
lean_dec_ref(v_m_856_);
v_r_859_ = lean_box(v_res_858_);
return v_r_859_;
}
}
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg(lean_object* v_e_860_, lean_object* v_a_861_){
_start:
{
lean_object* v___x_863_; lean_object* v_checked_864_; uint8_t v___x_865_; 
v___x_863_ = lean_st_ref_get(v_a_861_);
v_checked_864_ = lean_ctor_get(v___x_863_, 1);
lean_inc_ref(v_checked_864_);
lean_dec(v___x_863_);
v___x_865_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg(v_checked_864_, v_e_860_);
lean_dec_ref(v_checked_864_);
if (v___x_865_ == 0)
{
lean_object* v___x_866_; lean_object* v_visited_867_; lean_object* v_checked_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_878_; 
v___x_866_ = lean_st_ref_take(v_a_861_);
v_visited_867_ = lean_ctor_get(v___x_866_, 0);
v_checked_868_ = lean_ctor_get(v___x_866_, 1);
v_isSharedCheck_878_ = !lean_is_exclusive(v___x_866_);
if (v_isSharedCheck_878_ == 0)
{
v___x_870_ = v___x_866_;
v_isShared_871_ = v_isSharedCheck_878_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_checked_868_);
lean_inc(v_visited_867_);
lean_dec(v___x_866_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_878_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_872_ = lean_box(0);
v___x_873_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7___redArg(v_checked_868_, v_e_860_, v___x_872_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 1, v___x_873_);
v___x_875_ = v___x_870_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_visited_867_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_873_);
v___x_875_ = v_reuseFailAlloc_877_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_876_; 
v___x_876_ = lean_st_ref_put(v_a_861_, v___x_875_);
return v___x_865_;
}
}
}
else
{
lean_dec_ref(v_e_860_);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg___boxed(lean_object* v_e_879_, lean_object* v_a_880_, lean_object* v___y_881_){
_start:
{
uint8_t v_res_882_; lean_object* v_r_883_; 
v_res_882_ = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg(v_e_879_, v_a_880_);
lean_dec(v_a_880_);
v_r_883_ = lean_box(v_res_882_);
return v_r_883_;
}
}
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg(lean_object* v_e_884_, lean_object* v_a_885_){
_start:
{
lean_object* v___x_887_; lean_object* v_visited_888_; size_t v___x_889_; size_t v___x_890_; size_t v___x_891_; lean_object* v___x_892_; size_t v___x_893_; uint8_t v___x_894_; 
v___x_887_ = lean_st_ref_get(v_a_885_);
v_visited_888_ = lean_ctor_get(v___x_887_, 0);
lean_inc_ref(v_visited_888_);
lean_dec(v___x_887_);
v___x_889_ = lean_ptr_addr(v_e_884_);
v___x_890_ = ((size_t)8191ULL);
v___x_891_ = lean_usize_mod(v___x_889_, v___x_890_);
v___x_892_ = lean_array_uget(v_visited_888_, v___x_891_);
lean_dec_ref(v_visited_888_);
v___x_893_ = lean_ptr_addr(v___x_892_);
lean_dec(v___x_892_);
v___x_894_ = lean_usize_dec_eq(v___x_893_, v___x_889_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; lean_object* v_visited_896_; lean_object* v_checked_897_; lean_object* v___x_899_; uint8_t v_isShared_900_; uint8_t v_isSharedCheck_906_; 
v___x_895_ = lean_st_ref_take(v_a_885_);
v_visited_896_ = lean_ctor_get(v___x_895_, 0);
v_checked_897_ = lean_ctor_get(v___x_895_, 1);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_895_);
if (v_isSharedCheck_906_ == 0)
{
v___x_899_ = v___x_895_;
v_isShared_900_ = v_isSharedCheck_906_;
goto v_resetjp_898_;
}
else
{
lean_inc(v_checked_897_);
lean_inc(v_visited_896_);
lean_dec(v___x_895_);
v___x_899_ = lean_box(0);
v_isShared_900_ = v_isSharedCheck_906_;
goto v_resetjp_898_;
}
v_resetjp_898_:
{
lean_object* v___x_901_; lean_object* v___x_903_; 
v___x_901_ = lean_array_uset(v_visited_896_, v___x_891_, v_e_884_);
if (v_isShared_900_ == 0)
{
lean_ctor_set(v___x_899_, 0, v___x_901_);
v___x_903_ = v___x_899_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_901_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_checked_897_);
v___x_903_ = v_reuseFailAlloc_905_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v___x_904_; 
v___x_904_ = lean_st_ref_put(v_a_885_, v___x_903_);
return v___x_894_;
}
}
}
else
{
lean_dec_ref(v_e_884_);
return v___x_894_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_e_907_, lean_object* v_a_908_, lean_object* v___y_909_){
_start:
{
uint8_t v_res_910_; lean_object* v_r_911_; 
v_res_910_ = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg(v_e_907_, v_a_908_);
lean_dec(v_a_908_);
v_r_911_ = lean_box(v_res_910_);
return v_r_911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(lean_object* v_p_912_, lean_object* v_f_913_, uint8_t v_stopWhenVisited_914_, lean_object* v_e_915_, lean_object* v_a_916_, lean_object* v___y_917_){
_start:
{
lean_object* v___y_920_; lean_object* v_d_921_; lean_object* v_b_922_; lean_object* v___y_923_; lean_object* v___y_927_; lean_object* v___y_928_; uint8_t v___x_948_; 
lean_inc_ref(v_e_915_);
v___x_948_ = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg(v_e_915_, v_a_916_);
if (v___x_948_ == 0)
{
lean_object* v___x_949_; uint8_t v___x_950_; 
lean_inc_ref(v_p_912_);
lean_inc_ref(v_e_915_);
v___x_949_ = lean_apply_1(v_p_912_, v_e_915_);
v___x_950_ = lean_unbox(v___x_949_);
if (v___x_950_ == 0)
{
v___y_927_ = v_a_916_;
v___y_928_ = v___y_917_;
goto v___jp_926_;
}
else
{
uint8_t v___x_951_; 
lean_inc_ref(v_e_915_);
v___x_951_ = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg(v_e_915_, v_a_916_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; 
lean_inc_ref(v_f_913_);
lean_inc(v___y_917_);
lean_inc_ref(v_e_915_);
v___x_952_ = lean_apply_3(v_f_913_, v_e_915_, v___y_917_, lean_box(0));
if (v_stopWhenVisited_914_ == 0)
{
v___y_927_ = v_a_916_;
v___y_928_ = v___y_917_;
goto v___jp_926_;
}
else
{
lean_object* v___x_953_; 
lean_dec_ref(v_e_915_);
lean_dec_ref(v_f_913_);
lean_dec_ref(v_p_912_);
v___x_953_ = lean_box(0);
return v___x_953_;
}
}
else
{
v___y_927_ = v_a_916_;
v___y_928_ = v___y_917_;
goto v___jp_926_;
}
}
}
else
{
lean_object* v___x_954_; 
lean_dec_ref(v_e_915_);
lean_dec_ref(v_f_913_);
lean_dec_ref(v_p_912_);
v___x_954_ = lean_box(0);
return v___x_954_;
}
v___jp_919_:
{
lean_object* v___x_924_; 
lean_inc_ref(v_f_913_);
lean_inc_ref(v_p_912_);
v___x_924_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_912_, v_f_913_, v_stopWhenVisited_914_, v_d_921_, v___y_923_, v___y_920_);
v_e_915_ = v_b_922_;
v_a_916_ = v___y_923_;
v___y_917_ = v___y_920_;
goto _start;
}
v___jp_926_:
{
switch(lean_ptr_tag(v_e_915_))
{
case 7:
{
lean_object* v_binderType_929_; lean_object* v_body_930_; 
v_binderType_929_ = lean_ctor_get(v_e_915_, 1);
lean_inc_ref(v_binderType_929_);
v_body_930_ = lean_ctor_get(v_e_915_, 2);
lean_inc_ref(v_body_930_);
lean_dec_ref_known(v_e_915_, 3);
v___y_920_ = v___y_928_;
v_d_921_ = v_binderType_929_;
v_b_922_ = v_body_930_;
v___y_923_ = v___y_927_;
goto v___jp_919_;
}
case 6:
{
lean_object* v_binderType_931_; lean_object* v_body_932_; 
v_binderType_931_ = lean_ctor_get(v_e_915_, 1);
lean_inc_ref(v_binderType_931_);
v_body_932_ = lean_ctor_get(v_e_915_, 2);
lean_inc_ref(v_body_932_);
lean_dec_ref_known(v_e_915_, 3);
v___y_920_ = v___y_928_;
v_d_921_ = v_binderType_931_;
v_b_922_ = v_body_932_;
v___y_923_ = v___y_927_;
goto v___jp_919_;
}
case 8:
{
lean_object* v_type_933_; lean_object* v_value_934_; lean_object* v_body_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v_type_933_ = lean_ctor_get(v_e_915_, 1);
lean_inc_ref(v_type_933_);
v_value_934_ = lean_ctor_get(v_e_915_, 2);
lean_inc_ref(v_value_934_);
v_body_935_ = lean_ctor_get(v_e_915_, 3);
lean_inc_ref(v_body_935_);
lean_dec_ref_known(v_e_915_, 4);
lean_inc_ref_n(v_f_913_, 2);
lean_inc_ref_n(v_p_912_, 2);
v___x_936_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_912_, v_f_913_, v_stopWhenVisited_914_, v_type_933_, v___y_927_, v___y_928_);
v___x_937_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_912_, v_f_913_, v_stopWhenVisited_914_, v_value_934_, v___y_927_, v___y_928_);
v_e_915_ = v_body_935_;
v_a_916_ = v___y_927_;
v___y_917_ = v___y_928_;
goto _start;
}
case 5:
{
lean_object* v_fn_939_; lean_object* v_arg_940_; lean_object* v___x_941_; 
v_fn_939_ = lean_ctor_get(v_e_915_, 0);
lean_inc_ref(v_fn_939_);
v_arg_940_ = lean_ctor_get(v_e_915_, 1);
lean_inc_ref(v_arg_940_);
lean_dec_ref_known(v_e_915_, 2);
lean_inc_ref(v_f_913_);
lean_inc_ref(v_p_912_);
v___x_941_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_912_, v_f_913_, v_stopWhenVisited_914_, v_fn_939_, v___y_927_, v___y_928_);
v_e_915_ = v_arg_940_;
v_a_916_ = v___y_927_;
v___y_917_ = v___y_928_;
goto _start;
}
case 10:
{
lean_object* v_expr_943_; 
v_expr_943_ = lean_ctor_get(v_e_915_, 1);
lean_inc_ref(v_expr_943_);
lean_dec_ref_known(v_e_915_, 2);
v_e_915_ = v_expr_943_;
v_a_916_ = v___y_927_;
v___y_917_ = v___y_928_;
goto _start;
}
case 11:
{
lean_object* v_struct_945_; 
v_struct_945_ = lean_ctor_get(v_e_915_, 2);
lean_inc_ref(v_struct_945_);
lean_dec_ref_known(v_e_915_, 3);
v_e_915_ = v_struct_945_;
v_a_916_ = v___y_927_;
v___y_917_ = v___y_928_;
goto _start;
}
default: 
{
lean_object* v___x_947_; 
lean_dec_ref(v_e_915_);
lean_dec_ref(v_f_913_);
lean_dec_ref(v_p_912_);
v___x_947_ = lean_box(0);
return v___x_947_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg___boxed(lean_object* v_p_955_, lean_object* v_f_956_, lean_object* v_stopWhenVisited_957_, lean_object* v_e_958_, lean_object* v_a_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
uint8_t v_stopWhenVisited_boxed_962_; lean_object* v_res_963_; 
v_stopWhenVisited_boxed_962_ = lean_unbox(v_stopWhenVisited_957_);
v_res_963_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_955_, v_f_956_, v_stopWhenVisited_boxed_962_, v_e_958_, v_a_959_, v___y_960_);
lean_dec(v___y_960_);
lean_dec(v_a_959_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg(lean_object* v_p_964_, lean_object* v_f_965_, lean_object* v_e_966_, uint8_t v_stopWhenVisited_967_, lean_object* v___y_968_){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_970_ = l_Lean_ForEachExprWhere_initCache;
v___x_971_ = lean_st_mk_ref(v___x_970_);
v___x_972_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_964_, v_f_965_, v_stopWhenVisited_967_, v_e_966_, v___x_971_, v___y_968_);
v___x_973_ = lean_st_ref_get(v___x_971_);
lean_dec(v___x_971_);
lean_dec(v___x_973_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg___boxed(lean_object* v_p_974_, lean_object* v_f_975_, lean_object* v_e_976_, lean_object* v_stopWhenVisited_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
uint8_t v_stopWhenVisited_boxed_980_; lean_object* v_res_981_; 
v_stopWhenVisited_boxed_980_ = lean_unbox(v_stopWhenVisited_977_);
v_res_981_ = l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg(v_p_974_, v_f_975_, v_e_976_, v_stopWhenVisited_boxed_980_, v___y_978_);
lean_dec(v___y_978_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1(lean_object* v_usedInstIdxs_983_, lean_object* v___f_984_, lean_object* v_e_985_, uint8_t v___x_986_, lean_object* v_x_987_){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_989_ = lean_st_mk_ref(v_usedInstIdxs_983_);
v___x_990_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___closed__0));
v___x_991_ = l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg(v___x_990_, v___f_984_, v_e_985_, v___x_986_, v___x_989_);
v___x_992_ = lean_st_ref_get(v___x_989_);
lean_dec(v___x_989_);
v___x_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_991_);
lean_ctor_set(v___x_993_, 1, v___x_992_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___boxed(lean_object* v_usedInstIdxs_994_, lean_object* v___f_995_, lean_object* v_e_996_, lean_object* v___x_997_, lean_object* v_x_998_, lean_object* v___y_999_){
_start:
{
uint8_t v___x_4805__boxed_1000_; lean_object* v_res_1001_; 
v___x_4805__boxed_1000_ = lean_unbox(v___x_997_);
v_res_1001_ = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1(v_usedInstIdxs_994_, v___f_995_, v_e_996_, v___x_4805__boxed_1000_, v_x_998_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts(lean_object* v_usedInstIdxs_1002_, lean_object* v_localInst2Index_1003_, lean_object* v_e_1004_){
_start:
{
if (!lean_is_scalar(v_localInst2Index_1003_))
{
lean_object* v___f_1005_; uint8_t v___x_1006_; lean_object* v___x_1007_; lean_object* v___f_1008_; lean_object* v___x_1009_; lean_object* v_snd_1010_; 
v___f_1005_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1005_, 0, v_localInst2Index_1003_);
v___x_1006_ = 0;
v___x_1007_ = lean_box(v___x_1006_);
v___f_1008_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts___lam__1___boxed), 6, 4);
lean_closure_set(v___f_1008_, 0, v_usedInstIdxs_1002_);
lean_closure_set(v___f_1008_, 1, v___f_1005_);
lean_closure_set(v___f_1008_, 2, v_e_1004_);
lean_closure_set(v___f_1008_, 3, v___x_1007_);
v___x_1009_ = l_runST___redArg(v___f_1008_);
v_snd_1010_ = lean_ctor_get(v___x_1009_, 1);
lean_inc(v_snd_1010_);
lean_dec(v___x_1009_);
return v_snd_1010_;
}
else
{
lean_dec_ref(v_e_1004_);
return v_usedInstIdxs_1002_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0(lean_object* v_00_u03b4_1011_, lean_object* v_t_1012_, lean_object* v_k_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___redArg(v_t_1012_, v_k_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0___boxed(lean_object* v_00_u03b4_1015_, lean_object* v_t_1016_, lean_object* v_k_1017_){
_start:
{
lean_object* v_res_1018_; 
v_res_1018_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__0(v_00_u03b4_1015_, v_t_1016_, v_k_1017_);
lean_dec(v_k_1017_);
lean_dec(v_t_1016_);
return v_res_1018_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1(lean_object* v_00_u03b2_1019_, lean_object* v_k_1020_, lean_object* v_t_1021_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg(v_k_1020_, v_t_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___boxed(lean_object* v_00_u03b2_1023_, lean_object* v_k_1024_, lean_object* v_t_1025_){
_start:
{
uint8_t v_res_1026_; lean_object* v_r_1027_; 
v_res_1026_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1(v_00_u03b2_1023_, v_k_1024_, v_t_1025_);
lean_dec(v_t_1025_);
lean_dec(v_k_1024_);
v_r_1027_ = lean_box(v_res_1026_);
return v_r_1027_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2(lean_object* v_00_u03b2_1028_, lean_object* v_k_1029_, lean_object* v_v_1030_, lean_object* v_t_1031_, lean_object* v_hl_1032_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__2___redArg(v_k_1029_, v_v_1030_, v_t_1031_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3(lean_object* v_x_1034_, lean_object* v_p_1035_, lean_object* v_f_1036_, lean_object* v_e_1037_, uint8_t v_stopWhenVisited_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___redArg(v_p_1035_, v_f_1036_, v_e_1037_, v_stopWhenVisited_1038_, v___y_1039_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3___boxed(lean_object* v_x_1042_, lean_object* v_p_1043_, lean_object* v_f_1044_, lean_object* v_e_1045_, lean_object* v_stopWhenVisited_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
uint8_t v_stopWhenVisited_boxed_1049_; lean_object* v_res_1050_; 
v_stopWhenVisited_boxed_1049_ = lean_unbox(v_stopWhenVisited_1046_);
v_res_1050_ = l_Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3(v_x_1042_, v_p_1043_, v_f_1044_, v_e_1045_, v_stopWhenVisited_boxed_1049_, v___y_1047_);
lean_dec(v___y_1047_);
return v_res_1050_;
}
}
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4(lean_object* v_x_1051_, lean_object* v_e_1052_, lean_object* v_a_1053_, lean_object* v___y_1054_){
_start:
{
uint8_t v___x_1056_; 
v___x_1056_ = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___redArg(v_e_1052_, v_a_1053_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4___boxed(lean_object* v_x_1057_, lean_object* v_e_1058_, lean_object* v_a_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
uint8_t v_res_1062_; lean_object* v_r_1063_; 
v_res_1062_ = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__4(v_x_1057_, v_e_1058_, v_a_1059_, v___y_1060_);
lean_dec(v___y_1060_);
lean_dec(v_a_1059_);
v_r_1063_ = lean_box(v_res_1062_);
return v_r_1063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3(lean_object* v_x_1064_, lean_object* v_p_1065_, lean_object* v_f_1066_, uint8_t v_stopWhenVisited_1067_, lean_object* v_e_1068_, lean_object* v_a_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___redArg(v_p_1065_, v_f_1066_, v_stopWhenVisited_1067_, v_e_1068_, v_a_1069_, v___y_1070_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3___boxed(lean_object* v_x_1073_, lean_object* v_p_1074_, lean_object* v_f_1075_, lean_object* v_stopWhenVisited_1076_, lean_object* v_e_1077_, lean_object* v_a_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
uint8_t v_stopWhenVisited_boxed_1081_; lean_object* v_res_1082_; 
v_stopWhenVisited_boxed_1081_ = lean_unbox(v_stopWhenVisited_1076_);
v_res_1082_ = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3(v_x_1073_, v_p_1074_, v_f_1075_, v_stopWhenVisited_boxed_1081_, v_e_1077_, v_a_1078_, v___y_1079_);
lean_dec(v___y_1079_);
lean_dec(v_a_1078_);
return v_res_1082_;
}
}
LEAN_EXPORT uint8_t l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5(lean_object* v_x_1083_, lean_object* v_e_1084_, lean_object* v_a_1085_, lean_object* v___y_1086_){
_start:
{
uint8_t v___x_1088_; 
v___x_1088_ = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___redArg(v_e_1084_, v_a_1085_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5___boxed(lean_object* v_x_1089_, lean_object* v_e_1090_, lean_object* v_a_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
uint8_t v_res_1094_; lean_object* v_r_1095_; 
v_res_1094_ = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5(v_x_1089_, v_e_1090_, v_a_1091_, v___y_1092_);
lean_dec(v___y_1092_);
lean_dec(v_a_1091_);
v_r_1095_ = lean_box(v_res_1094_);
return v_r_1095_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6(lean_object* v_00_u03b2_1096_, lean_object* v_m_1097_, lean_object* v_a_1098_){
_start:
{
uint8_t v___x_1099_; 
v___x_1099_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___redArg(v_m_1097_, v_a_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1100_, lean_object* v_m_1101_, lean_object* v_a_1102_){
_start:
{
uint8_t v_res_1103_; lean_object* v_r_1104_; 
v_res_1103_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6(v_00_u03b2_1100_, v_m_1101_, v_a_1102_);
lean_dec_ref(v_a_1102_);
lean_dec_ref(v_m_1101_);
v_r_1104_ = lean_box(v_res_1103_);
return v_r_1104_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7(lean_object* v_00_u03b2_1105_, lean_object* v_m_1106_, lean_object* v_a_1107_, lean_object* v_b_1108_){
_start:
{
lean_object* v___x_1109_; 
v___x_1109_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7___redArg(v_m_1106_, v_a_1107_, v_b_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_1110_, lean_object* v_a_1111_, lean_object* v_x_1112_){
_start:
{
uint8_t v___x_1113_; 
v___x_1113_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___redArg(v_a_1111_, v_x_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1114_, lean_object* v_a_1115_, lean_object* v_x_1116_){
_start:
{
uint8_t v_res_1117_; lean_object* v_r_1118_; 
v_res_1117_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__6_spec__7(v_00_u03b2_1114_, v_a_1115_, v_x_1116_);
lean_dec(v_x_1116_);
lean_dec_ref(v_a_1115_);
v_r_1118_ = lean_box(v_res_1117_);
return v_r_1118_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_1119_, lean_object* v_data_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9___redArg(v_data_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10(lean_object* v_00_u03b2_1122_, lean_object* v_i_1123_, lean_object* v_source_1124_, lean_object* v_target_1125_){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10___redArg(v_i_1123_, v_source_1124_, v_target_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10_spec__11(lean_object* v_00_u03b2_1127_, lean_object* v_x_1128_, lean_object* v_x_1129_){
_start:
{
lean_object* v___x_1130_; 
v___x_1130_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__3_spec__3_spec__5_spec__7_spec__9_spec__10_spec__11___redArg(v_x_1128_, v_x_1129_);
return v___x_1130_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10(void){
_start:
{
lean_object* v___x_1147_; 
v___x_1147_ = l_Array_mkArray0___redArg();
return v___x_1147_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17(void){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1162_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__0));
v___x_1163_ = l_String_toRawSubstring_x27(v___x_1162_);
return v___x_1163_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg(lean_object* v_upperBound_1176_, lean_object* v_usedInstIdxs_1177_, lean_object* v_a_1178_, lean_object* v_b_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
lean_object* v_a_1184_; uint8_t v___x_1189_; 
v___x_1189_ = lean_nat_dec_lt(v_a_1178_, v_upperBound_1176_);
if (v___x_1189_ == 0)
{
uint8_t v_tag_1190_; 
lean_dec(v_a_1178_);
v_tag_1190_ = 0;
struct lean_results_1 _res = {v_b_1179_, v_tag_1190_};
return _res;
}
else
{
lean_object* v_fst_1191_; lean_object* v_snd_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1240_; 
v_fst_1191_ = lean_ctor_get(v_b_1179_, 0);
v_snd_1192_ = lean_ctor_get(v_b_1179_, 1);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_b_1179_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1194_ = v_b_1179_;
v_isShared_1195_ = v_isSharedCheck_1240_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_snd_1192_);
lean_inc(v_fst_1191_);
lean_dec(v_b_1179_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1240_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1196_; lean_object* v___y_1197_; uint8_t v___y_1198_; 
v___x_1196_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1196_, v___y_1180_, v___y_1181_);
v___y_1197_ = _res.v0;
v___y_1198_ = _res.v1;
}
if (v___y_1198_ == 0)
{
lean_object* v_toCold_1199_; lean_object* v_ref_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; uint8_t v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v_toCold_1199_ = lean_ctor_get(v___y_1180_, 0);
v_ref_1200_ = lean_ctor_get(v___y_1180_, 2);
v___x_1201_ = l_Lean_mkIdent(v___y_1197_);
lean_inc(v___x_1201_);
v___x_1202_ = lean_array_push(v_fst_1191_, v___x_1201_);
v___x_1203_ = 0;
v___x_1204_ = l_Lean_SourceInfo_fromRef(v_ref_1200_, v___x_1203_);
v___x_1205_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__6));
v___x_1206_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__7));
lean_inc_n(v___x_1204_, 5);
v___x_1207_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1204_);
lean_ctor_set(v___x_1207_, 1, v___x_1206_);
v___x_1208_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__9));
v___x_1209_ = l_Lean_Syntax_node1(v___x_1204_, v___x_1208_, v___x_1201_);
v___x_1210_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10);
v___x_1211_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1204_);
lean_ctor_set(v___x_1211_, 1, v___x_1208_);
lean_ctor_set(v___x_1211_, 2, v___x_1210_);
v___x_1212_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__11));
v___x_1213_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1204_);
lean_ctor_set(v___x_1213_, 1, v___x_1212_);
lean_inc_ref(v___x_1211_);
lean_inc(v___x_1209_);
v___x_1214_ = l_Lean_Syntax_node4(v___x_1204_, v___x_1205_, v___x_1207_, v___x_1209_, v___x_1211_, v___x_1213_);
v___x_1215_ = lean_array_push(v_snd_1192_, v___x_1214_);
v___x_1216_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts_spec__1___redArg(v_a_1178_, v_usedInstIdxs_1177_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1218_; 
lean_dec_ref_known(v___x_1211_, 3);
lean_dec(v___x_1209_);
lean_dec(v___x_1204_);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 1, v___x_1215_);
lean_ctor_set(v___x_1194_, 0, v___x_1202_);
v___x_1218_ = v___x_1194_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v___x_1215_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
v_a_1184_ = v___x_1218_;
goto v___jp_1183_;
}
}
else
{
lean_object* v_quotContext_1220_; lean_object* v_currMacroScope_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1237_; 
v_quotContext_1220_ = lean_ctor_get(v_toCold_1199_, 8);
v_currMacroScope_1221_ = lean_ctor_get(v_toCold_1199_, 9);
v___x_1222_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__13));
v___x_1223_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__14));
lean_inc_n(v___x_1204_, 4);
v___x_1224_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1204_);
lean_ctor_set(v___x_1224_, 1, v___x_1223_);
v___x_1225_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16));
v___x_1226_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17);
v___x_1227_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1));
lean_inc(v_currMacroScope_1221_);
lean_inc(v_quotContext_1220_);
v___x_1228_ = l_Lean_addMacroScope(v_quotContext_1220_, v___x_1227_, v_currMacroScope_1221_);
v___x_1229_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__21));
v___x_1230_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1204_);
lean_ctor_set(v___x_1230_, 1, v___x_1226_);
lean_ctor_set(v___x_1230_, 2, v___x_1228_);
lean_ctor_set(v___x_1230_, 3, v___x_1229_);
v___x_1231_ = l_Lean_Syntax_node2(v___x_1204_, v___x_1225_, v___x_1230_, v___x_1209_);
v___x_1232_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__22));
v___x_1233_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1204_);
lean_ctor_set(v___x_1233_, 1, v___x_1232_);
v___x_1234_ = l_Lean_Syntax_node4(v___x_1204_, v___x_1222_, v___x_1224_, v___x_1211_, v___x_1231_, v___x_1233_);
v___x_1235_ = lean_array_push(v___x_1215_, v___x_1234_);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 1, v___x_1235_);
lean_ctor_set(v___x_1194_, 0, v___x_1202_);
v___x_1237_ = v___x_1194_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v___x_1235_);
v___x_1237_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
v_a_1184_ = v___x_1237_;
goto v___jp_1183_;
}
}
}
else
{
uint8_t v_tag_1239_; 
lean_del_object(v___x_1194_);
lean_dec(v_snd_1192_);
lean_dec(v_fst_1191_);
lean_dec(v_a_1178_);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1197_, v_tag_1239_};
return _res;
}
}
}
v___jp_1183_:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = lean_unsigned_to_nat(1u);
v___x_1186_ = lean_nat_add(v_a_1178_, v___x_1185_);
lean_dec(v_a_1178_);
v_a_1178_ = v___x_1186_;
v_b_1179_ = v_a_1184_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___boxed(lean_object* v_upperBound_1241_, lean_object* v_usedInstIdxs_1242_, lean_object* v_a_1243_, lean_object* v_b_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
lean_object* v_res_1248_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg(v_upperBound_1241_, v_usedInstIdxs_1242_, v_a_1243_, v_b_1244_, v___y_1245_, v___y_1246_);
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v_usedInstIdxs_1242_);
lean_dec(v_upperBound_1241_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5(lean_object* v_x_1256_, lean_object* v_x_1257_){
_start:
{
if (!lean_is_scalar(v_x_1257_))
{
lean_object* v_head_1258_; lean_object* v_tail_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1281_; 
v_head_1258_ = lean_ctor_get(v_x_1257_, 0);
v_tail_1259_ = lean_ctor_get(v_x_1257_, 1);
v_isSharedCheck_1281_ = !lean_is_exclusive(v_x_1257_);
if (v_isSharedCheck_1281_ == 0)
{
v___x_1261_ = v_x_1257_;
v_isShared_1262_ = v_isSharedCheck_1281_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_tail_1259_);
lean_inc(v_head_1258_);
lean_dec(v_x_1257_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1281_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v_before_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1279_; 
v_before_1263_ = lean_ctor_get(v_head_1258_, 0);
v_isSharedCheck_1279_ = !lean_is_exclusive(v_head_1258_);
if (v_isSharedCheck_1279_ == 0)
{
lean_object* v_unused_1280_; 
v_unused_1280_ = lean_ctor_get(v_head_1258_, 1);
lean_dec(v_unused_1280_);
v___x_1265_ = v_head_1258_;
v_isShared_1266_ = v_isSharedCheck_1279_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_before_1263_);
lean_dec(v_head_1258_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1279_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1267_; lean_object* v___x_1269_; 
v___x_1267_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__0));
if (v_isShared_1266_ == 0)
{
lean_ctor_set_tag(v___x_1265_, 8);
lean_ctor_set(v___x_1265_, 1, v___x_1267_);
lean_ctor_set(v___x_1265_, 0, v_x_1256_);
v___x_1269_ = v___x_1265_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v_x_1256_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
lean_object* v___x_1270_; lean_object* v___x_1272_; 
v___x_1270_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__3));
if (v_isShared_1262_ == 0)
{
lean_ctor_set_tag(v___x_1261_, 8);
lean_ctor_set(v___x_1261_, 1, v___x_1270_);
lean_ctor_set(v___x_1261_, 0, v___x_1269_);
v___x_1272_ = v___x_1261_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1269_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v___x_1270_);
v___x_1272_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1273_ = l_Lean_MessageData_ofSyntax(v_before_1263_);
v___x_1274_ = l_Lean_indentD(v___x_1273_);
v___x_1275_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1272_);
lean_ctor_set(v___x_1275_, 1, v___x_1274_);
v_x_1256_ = v___x_1275_;
v_x_1257_ = v_tail_1259_;
goto _start;
}
}
}
}
}
else
{
return v_x_1256_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(lean_object* v_opts_1282_, lean_object* v_opt_1283_){
_start:
{
lean_object* v_name_1284_; lean_object* v_defValue_1285_; lean_object* v_map_1286_; lean_object* v___x_1287_; 
v_name_1284_ = lean_ctor_get(v_opt_1283_, 0);
v_defValue_1285_ = lean_ctor_get(v_opt_1283_, 1);
v_map_1286_ = lean_ctor_get(v_opts_1282_, 0);
v___x_1287_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1286_, v_name_1284_);
if (!lean_is_scalar(v___x_1287_))
{
lean_object* v_val_1289_; 
v_val_1289_ = lean_ctor_get(v___x_1287_, 0);
lean_inc(v_val_1289_);
lean_dec_ref_known(v___x_1287_, 1);
if (lean_obj_tag(v_val_1289_) == 1)
{
uint8_t v_v_1290_; 
v_v_1290_ = lean_ctor_get_uint8(v_val_1289_, 0);
lean_dec_ref_known(v_val_1289_, 0);
return v_v_1290_;
}
else
{
uint8_t v___x_1291_; 
lean_dec(v_val_1289_);
v___x_1291_ = lean_unbox(v_defValue_1285_);
return v___x_1291_;
}
}
else
{
uint8_t v___x_1288_; 
v___x_1288_ = lean_unbox(v_defValue_1285_);
return v___x_1288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_opts_1292_, lean_object* v_opt_1293_){
_start:
{
uint8_t v_res_1294_; lean_object* v_r_1295_; 
v_res_1294_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_opts_1292_, v_opt_1293_);
lean_dec_ref(v_opt_1293_);
lean_dec_ref(v_opts_1292_);
v_r_1295_ = lean_box(v_res_1294_);
return v_r_1295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg(lean_object* v_msgData_1301_, lean_object* v_macroStack_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; 
v___x_1305_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1303_);
v___x_1306_ = l_Lean_Elab_pp_macroStack;
v___x_1307_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v___x_1305_, v___x_1306_);
lean_dec_ref(v___x_1305_);
if (v___x_1307_ == 0)
{
uint8_t v_tag_1308_; 
lean_dec(v_macroStack_1302_);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v_msgData_1301_, v_tag_1308_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1302_))
{
lean_object* v_head_1310_; lean_object* v_after_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1326_; 
v_head_1310_ = lean_ctor_get(v_macroStack_1302_, 0);
lean_inc(v_head_1310_);
v_after_1311_ = lean_ctor_get(v_head_1310_, 1);
v_isSharedCheck_1326_ = !lean_is_exclusive(v_head_1310_);
if (v_isSharedCheck_1326_ == 0)
{
lean_object* v_unused_1327_; 
v_unused_1327_ = lean_ctor_get(v_head_1310_, 0);
lean_dec(v_unused_1327_);
v___x_1313_ = v_head_1310_;
v_isShared_1314_ = v_isSharedCheck_1326_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_after_1311_);
lean_dec(v_head_1310_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1326_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1315_; lean_object* v___x_1317_; 
v___x_1315_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__0));
if (v_isShared_1314_ == 0)
{
lean_ctor_set_tag(v___x_1313_, 8);
lean_ctor_set(v___x_1313_, 1, v___x_1315_);
lean_ctor_set(v___x_1313_, 0, v_msgData_1301_);
v___x_1317_ = v___x_1313_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_msgData_1301_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v___x_1315_);
v___x_1317_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v_msgData_1322_; lean_object* v___x_1323_; uint8_t v_tag_1324_; 
v___x_1318_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__2));
v___x_1319_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1317_);
lean_ctor_set(v___x_1319_, 1, v___x_1318_);
v___x_1320_ = l_Lean_MessageData_ofSyntax(v_after_1311_);
v___x_1321_ = l_Lean_indentD(v___x_1320_);
v_msgData_1322_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1322_, 0, v___x_1319_);
lean_ctor_set(v_msgData_1322_, 1, v___x_1321_);
v___x_1323_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5(v_msgData_1322_, v_macroStack_1302_);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1323_, v_tag_1324_};
return _res;
}
}
}
else
{
uint8_t v_tag_1309_; 
v_tag_1309_ = 0;
struct lean_results_1 _res = {v_msgData_1301_, v_tag_1309_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_msgData_1328_, lean_object* v_macroStack_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v_res_1332_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg(v_msgData_1328_, v_macroStack_1329_, v___y_1330_);
v_res_1332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1332_, 0, _res.v0);
}
lean_dec_ref(v___y_1330_);
return v_res_1332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(lean_object* v_msg_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v_ref_1341_; lean_object* v_macroStack_1342_; lean_object* v___x_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; lean_object* v___y_1346_; uint8_t v___y_1347_; lean_object* v___x_1348_; uint8_t v_tag_1349_; 
v_ref_1341_ = lean_ctor_get(v___y_1338_, 2);
v_macroStack_1342_ = lean_ctor_get(v___y_1334_, 1);
v___x_1343_ = l_Lean_Elab_getBetterRef(v_ref_1341_, v_macroStack_1342_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0(v_msg_1333_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
lean_inc(v_macroStack_1342_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg(v___y_1344_, v_macroStack_1342_, v___y_1338_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
v___x_1348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1343_);
lean_ctor_set(v___x_1348_, 1, v___y_1346_);
v_tag_1349_ = 1;
struct lean_results_1 _res = {v___x_1348_, v_tag_1349_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg___boxed(lean_object* v_msg_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_res_1358_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v_msg_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
v_res_1358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1358_, 0, _res.v0);
}
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
return v_res_1358_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1360_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__0));
v___x_1361_ = l_Lean_stringToMessageData(v___x_1360_);
return v___x_1361_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3(void){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1363_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__2));
v___x_1364_ = l_Lean_stringToMessageData(v___x_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1(lean_object* v_constName_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v___x_1373_; lean_object* v_env_1374_; lean_object* v___x_1375_; 
v___x_1373_ = lean_st_ref_get(v___y_1371_);
v_env_1374_ = lean_ctor_get(v___x_1373_, 0);
lean_inc_ref(v_env_1374_);
lean_dec(v___x_1373_);
v___x_1375_ = l_Lean_isInductiveCore_x3f(v_env_1374_, v_constName_1365_);
lean_dec_ref(v_env_1374_);
if (!lean_is_scalar(v___x_1375_))
{
lean_object* v_val_1384_; uint8_t v_tag_1385_; 
lean_dec(v_constName_1365_);
v_val_1384_ = lean_ctor_get(v___x_1375_, 0);
lean_inc(v_val_1384_);
lean_dec_ref_known(v___x_1375_, 1);
v_tag_1385_ = 0;
struct lean_results_1 _res = {v_val_1384_, v_tag_1385_};
return _res;
}
else
{
lean_object* v___x_1376_; uint8_t v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1376_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1);
v___x_1377_ = 0;
v___x_1378_ = l_Lean_MessageData_ofConstName(v_constName_1365_, v___x_1377_);
v___x_1379_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1376_);
lean_ctor_set(v___x_1379_, 1, v___x_1378_);
v___x_1380_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3);
v___x_1381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1379_);
lean_ctor_set(v___x_1381_, 1, v___x_1380_);
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v___x_1381_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___boxed(lean_object* v_constName_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_){
_start:
{
lean_object* v_res_1394_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1(v_constName_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
v_res_1394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1394_, 0, _res.v0);
}
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__0(size_t v_sz_1395_, size_t v_i_1396_, lean_object* v_bs_1397_){
_start:
{
uint8_t v___x_1398_; 
v___x_1398_ = lean_usize_dec_lt(v_i_1396_, v_sz_1395_);
if (v___x_1398_ == 0)
{
return v_bs_1397_;
}
else
{
lean_object* v_v_1399_; lean_object* v___x_1400_; lean_object* v_bs_x27_1401_; size_t v___x_1402_; size_t v___x_1403_; lean_object* v___x_1404_; 
v_v_1399_ = lean_array_uget(v_bs_1397_, v_i_1396_);
v___x_1400_ = lean_unsigned_to_nat(0u);
v_bs_x27_1401_ = lean_array_uset(v_bs_1397_, v_i_1396_, v___x_1400_);
v___x_1402_ = ((size_t)1ULL);
v___x_1403_ = lean_usize_add(v_i_1396_, v___x_1402_);
v___x_1404_ = lean_array_uset(v_bs_x27_1401_, v_i_1396_, v_v_1399_);
v_i_1396_ = v___x_1403_;
v_bs_1397_ = v___x_1404_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__0___boxed(lean_object* v_sz_1406_, lean_object* v_i_1407_, lean_object* v_bs_1408_){
_start:
{
size_t v_sz_boxed_1409_; size_t v_i_boxed_1410_; lean_object* v_res_1411_; 
v_sz_boxed_1409_ = lean_unbox_usize(v_sz_1406_);
lean_dec(v_sz_1406_);
v_i_boxed_1410_ = lean_unbox_usize(v_i_1407_);
lean_dec(v_i_1407_);
v_res_1411_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__0(v_sz_boxed_1409_, v_i_boxed_1410_, v_bs_1408_);
return v_res_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith(lean_object* v_inductiveTypeName_1489_, lean_object* v_instId_1490_, lean_object* v_usedInstIdxs_1491_, lean_object* v_auxFunId_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_){
_start:
{
lean_object* v___y_1500_; uint8_t v___y_1501_; 
lean_inc(v_inductiveTypeName_1489_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1(v_inductiveTypeName_1489_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
lean_object* v_numParams_1502_; lean_object* v_numIndices_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___y_1507_; uint8_t v___y_1508_; 
v_numParams_1502_ = lean_ctor_get(v___y_1500_, 1);
lean_inc(v_numParams_1502_);
v_numIndices_1503_ = lean_ctor_get(v___y_1500_, 2);
lean_inc(v_numIndices_1503_);
lean_dec(v___y_1500_);
v___x_1504_ = lean_unsigned_to_nat(0u);
v___x_1505_ = lean_nat_add(v_numParams_1502_, v_numIndices_1503_);
lean_dec(v_numIndices_1503_);
lean_dec(v_numParams_1502_);
v___x_1506_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__1));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg(v___x_1505_, v_usedInstIdxs_1491_, v___x_1504_, v___x_1506_, v_a_1497_, v_a_1498_);
v___y_1507_ = _res.v0;
v___y_1508_ = _res.v1;
}
lean_dec(v___x_1505_);
if (v___y_1508_ == 0)
{
lean_object* v_fst_1509_; lean_object* v_snd_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1579_; 
v_fst_1509_ = lean_ctor_get(v___y_1507_, 0);
v_snd_1510_ = lean_ctor_get(v___y_1507_, 1);
v_isSharedCheck_1579_ = !lean_is_exclusive(v___y_1507_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1512_ = v___y_1507_;
v_isShared_1513_ = v_isSharedCheck_1579_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_snd_1510_);
lean_inc(v_fst_1509_);
lean_dec(v___y_1507_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1579_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v_toCold_1514_; lean_object* v_ref_1515_; uint8_t v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1522_; 
v_toCold_1514_ = lean_ctor_get(v_a_1497_, 0);
v_ref_1515_ = lean_ctor_get(v_a_1497_, 2);
v___x_1516_ = 0;
v___x_1517_ = l_Lean_SourceInfo_fromRef(v_ref_1515_, v___x_1516_);
v___x_1518_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__16));
v___x_1519_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__3));
v___x_1520_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__4));
lean_inc(v___x_1517_);
if (v_isShared_1513_ == 0)
{
lean_ctor_set_tag(v___x_1512_, 2);
lean_ctor_set(v___x_1512_, 1, v___x_1520_);
lean_ctor_set(v___x_1512_, 0, v___x_1517_);
v___x_1522_ = v___x_1512_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v___x_1517_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v___x_1520_);
v___x_1522_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v_quotContext_1525_; lean_object* v_currMacroScope_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; size_t v_sz_1545_; size_t v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; uint8_t v_tag_1577_; 
v___x_1523_ = l_Lean_mkCIdent(v_inductiveTypeName_1489_);
lean_inc_n(v___x_1517_, 24);
v___x_1524_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1519_, v___x_1522_, v___x_1523_);
v_quotContext_1525_ = lean_ctor_get(v_toCold_1514_, 8);
v_currMacroScope_1526_ = lean_ctor_get(v_toCold_1514_, 9);
v___x_1527_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__9));
v___x_1528_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__10);
v___x_1529_ = l_Array_append___redArg(v___x_1528_, v_fst_1509_);
lean_dec(v_fst_1509_);
v___x_1530_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1517_);
lean_ctor_set(v___x_1530_, 1, v___x_1527_);
lean_ctor_set(v___x_1530_, 2, v___x_1529_);
v___x_1531_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1518_, v___x_1524_, v___x_1530_);
v___x_1532_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__7));
v___x_1533_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__9));
v___x_1534_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1517_);
lean_ctor_set(v___x_1534_, 1, v___x_1527_);
lean_ctor_set(v___x_1534_, 2, v___x_1528_);
lean_inc_ref_n(v___x_1534_, 12);
v___x_1535_ = l_Lean_Syntax_node7(v___x_1517_, v___x_1533_, v___x_1534_, v___x_1534_, v___x_1534_, v___x_1534_, v___x_1534_, v___x_1534_, v___x_1534_);
v___x_1536_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__10));
v___x_1537_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__11));
v___x_1538_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__13));
v___x_1539_ = l_Lean_Syntax_node1(v___x_1517_, v___x_1538_, v___x_1534_);
v___x_1540_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1517_);
lean_ctor_set(v___x_1540_, 1, v___x_1536_);
v___x_1541_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__15));
v___x_1542_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1541_, v_instId_1490_, v___x_1534_);
v___x_1543_ = l_Lean_Syntax_node1(v___x_1517_, v___x_1527_, v___x_1542_);
v___x_1544_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__17));
v_sz_1545_ = lean_array_size(v_snd_1510_);
v___x_1546_ = ((size_t)0ULL);
v___x_1547_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__0(v_sz_1545_, v___x_1546_, v_snd_1510_);
v___x_1548_ = l_Array_append___redArg(v___x_1528_, v___x_1547_);
lean_dec_ref(v___x_1547_);
v___x_1549_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1517_);
lean_ctor_set(v___x_1549_, 1, v___x_1527_);
lean_ctor_set(v___x_1549_, 2, v___x_1548_);
v___x_1550_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__19));
v___x_1551_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__20));
v___x_1552_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1517_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
v___x_1553_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__17);
v___x_1554_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1));
lean_inc(v_currMacroScope_1526_);
lean_inc(v_quotContext_1525_);
v___x_1555_ = l_Lean_addMacroScope(v_quotContext_1525_, v___x_1554_, v_currMacroScope_1526_);
v___x_1556_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg___closed__21));
v___x_1557_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1557_, 0, v___x_1517_);
lean_ctor_set(v___x_1557_, 1, v___x_1553_);
lean_ctor_set(v___x_1557_, 2, v___x_1555_);
lean_ctor_set(v___x_1557_, 3, v___x_1556_);
v___x_1558_ = l_Lean_Syntax_node1(v___x_1517_, v___x_1527_, v___x_1531_);
v___x_1559_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1518_, v___x_1557_, v___x_1558_);
v___x_1560_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1550_, v___x_1552_, v___x_1559_);
v___x_1561_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1544_, v___x_1549_, v___x_1560_);
v___x_1562_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__22));
v___x_1563_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__23));
v___x_1564_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1517_);
lean_ctor_set(v___x_1564_, 1, v___x_1563_);
v___x_1565_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__25));
v___x_1566_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__26));
v___x_1567_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1517_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
v___x_1568_ = l_Lean_Syntax_node1(v___x_1517_, v___x_1527_, v_auxFunId_1492_);
v___x_1569_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__27));
v___x_1570_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1517_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
v___x_1571_ = l_Lean_Syntax_node3(v___x_1517_, v___x_1565_, v___x_1567_, v___x_1568_, v___x_1570_);
v___x_1572_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___closed__30));
v___x_1573_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1572_, v___x_1534_, v___x_1534_);
v___x_1574_ = l_Lean_Syntax_node4(v___x_1517_, v___x_1562_, v___x_1564_, v___x_1571_, v___x_1573_, v___x_1534_);
v___x_1575_ = l_Lean_Syntax_node6(v___x_1517_, v___x_1537_, v___x_1539_, v___x_1540_, v___x_1534_, v___x_1543_, v___x_1561_, v___x_1574_);
v___x_1576_ = l_Lean_Syntax_node2(v___x_1517_, v___x_1532_, v___x_1535_, v___x_1575_);
v_tag_1577_ = 0;
struct lean_results_1 _res = {v___x_1576_, v_tag_1577_};
return _res;
}
}
}
else
{
uint8_t v_tag_1580_; 
lean_dec(v_auxFunId_1492_);
lean_dec(v_instId_1490_);
lean_dec(v_inductiveTypeName_1489_);
v_tag_1580_ = 1;
struct lean_results_1 _res = {v___y_1507_, v_tag_1580_};
return _res;
}
}
else
{
uint8_t v_tag_1581_; 
lean_dec(v_auxFunId_1492_);
lean_dec(v_instId_1490_);
lean_dec(v_inductiveTypeName_1489_);
v_tag_1581_ = 1;
struct lean_results_1 _res = {v___y_1500_, v_tag_1581_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith___boxed(lean_object* v_inductiveTypeName_1582_, lean_object* v_instId_1583_, lean_object* v_usedInstIdxs_1584_, lean_object* v_auxFunId_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v_res_1593_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith(v_inductiveTypeName_1582_, v_instId_1583_, v_usedInstIdxs_1584_, v_auxFunId_1585_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_);
v_res_1593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1593_, 0, _res.v0);
}
lean_dec(v_a_1591_);
lean_dec_ref(v_a_1590_);
lean_dec(v_a_1589_);
lean_dec_ref(v_a_1588_);
lean_dec(v_a_1587_);
lean_dec_ref(v_a_1586_);
lean_dec(v_usedInstIdxs_1584_);
return v_res_1593_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2(lean_object* v_upperBound_1594_, lean_object* v_usedInstIdxs_1595_, lean_object* v_inst_1596_, lean_object* v_R_1597_, lean_object* v_a_1598_, lean_object* v_b_1599_, lean_object* v_c_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___redArg(v_upperBound_1594_, v_usedInstIdxs_1595_, v_a_1598_, v_b_1599_, v___y_1605_, v___y_1606_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2___boxed(lean_object* v_upperBound_1610_, lean_object* v_usedInstIdxs_1611_, lean_object* v_inst_1612_, lean_object* v_R_1613_, lean_object* v_a_1614_, lean_object* v_b_1615_, lean_object* v_c_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v_res_1624_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__2(v_upperBound_1610_, v_usedInstIdxs_1611_, v_inst_1612_, v_R_1613_, v_a_1614_, v_b_1615_, v_c_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_);
v_res_1624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1624_, 0, _res.v0);
}
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec_ref(v___y_1619_);
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v_usedInstIdxs_1611_);
lean_dec(v_upperBound_1610_);
return v_res_1624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1(lean_object* v_00_u03b1_1625_, lean_object* v_msg_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v_msg_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___boxed(lean_object* v_00_u03b1_1636_, lean_object* v_msg_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
lean_object* v_res_1645_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1(v_00_u03b1_1636_, v_msg_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
return v_res_1645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2(lean_object* v_msgData_1646_, lean_object* v_macroStack_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg(v_msgData_1646_, v_macroStack_1647_, v___y_1652_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___boxed(lean_object* v_msgData_1657_, lean_object* v_macroStack_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_){
_start:
{
lean_object* v_res_1666_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2(v_msgData_1657_, v_macroStack_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
v_res_1666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1666_, 0, _res.v0);
}
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1663_);
lean_dec(v___y_1662_);
lean_dec_ref(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
return v_res_1666_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1667_ = lean_unsigned_to_nat(32u);
v___x_1668_ = lean_mk_empty_array_with_capacity(v___x_1667_);
v___x_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1668_);
return v___x_1669_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1670_ = ((size_t)5ULL);
v___x_1671_ = lean_unsigned_to_nat(0u);
v___x_1672_ = lean_unsigned_to_nat(32u);
v___x_1673_ = lean_mk_empty_array_with_capacity(v___x_1672_);
v___x_1674_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__0);
v___x_1675_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1675_, 0, v___x_1674_);
lean_ctor_set(v___x_1675_, 1, v___x_1673_);
lean_ctor_set(v___x_1675_, 2, v___x_1671_);
lean_ctor_set(v___x_1675_, 3, v___x_1671_);
lean_ctor_set_usize(v___x_1675_, 4, v___x_1670_);
return v___x_1675_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(lean_object* v___y_1676_){
_start:
{
lean_object* v___x_1678_; lean_object* v_traceState_1679_; lean_object* v_traces_1680_; lean_object* v___x_1681_; lean_object* v_traceState_1682_; lean_object* v_env_1683_; lean_object* v_nextMacroScope_1684_; lean_object* v_ngen_1685_; lean_object* v_auxDeclNGen_1686_; lean_object* v_cache_1687_; lean_object* v_recordedDeps_1688_; lean_object* v_messages_1689_; lean_object* v_infoState_1690_; lean_object* v_snapshotTasks_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1710_; 
v___x_1678_ = lean_st_ref_get(v___y_1676_);
v_traceState_1679_ = lean_ctor_get(v___x_1678_, 4);
lean_inc_ref(v_traceState_1679_);
lean_dec(v___x_1678_);
v_traces_1680_ = lean_ctor_get(v_traceState_1679_, 0);
lean_inc_ref(v_traces_1680_);
lean_dec_ref(v_traceState_1679_);
v___x_1681_ = lean_st_ref_take(v___y_1676_);
v_traceState_1682_ = lean_ctor_get(v___x_1681_, 4);
v_env_1683_ = lean_ctor_get(v___x_1681_, 0);
v_nextMacroScope_1684_ = lean_ctor_get(v___x_1681_, 1);
v_ngen_1685_ = lean_ctor_get(v___x_1681_, 2);
v_auxDeclNGen_1686_ = lean_ctor_get(v___x_1681_, 3);
v_cache_1687_ = lean_ctor_get(v___x_1681_, 5);
v_recordedDeps_1688_ = lean_ctor_get(v___x_1681_, 6);
v_messages_1689_ = lean_ctor_get(v___x_1681_, 7);
v_infoState_1690_ = lean_ctor_get(v___x_1681_, 8);
v_snapshotTasks_1691_ = lean_ctor_get(v___x_1681_, 9);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1693_ = v___x_1681_;
v_isShared_1694_ = v_isSharedCheck_1710_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_snapshotTasks_1691_);
lean_inc(v_infoState_1690_);
lean_inc(v_messages_1689_);
lean_inc(v_recordedDeps_1688_);
lean_inc(v_cache_1687_);
lean_inc(v_traceState_1682_);
lean_inc(v_auxDeclNGen_1686_);
lean_inc(v_ngen_1685_);
lean_inc(v_nextMacroScope_1684_);
lean_inc(v_env_1683_);
lean_dec(v___x_1681_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1710_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
uint64_t v_tid_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1708_; 
v_tid_1695_ = lean_ctor_get_uint64(v_traceState_1682_, sizeof(void*)*1);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_traceState_1682_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; 
v_unused_1709_ = lean_ctor_get(v_traceState_1682_, 0);
lean_dec(v_unused_1709_);
v___x_1697_ = v_traceState_1682_;
v_isShared_1698_ = v_isSharedCheck_1708_;
goto v_resetjp_1696_;
}
else
{
lean_dec(v_traceState_1682_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1708_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1699_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___closed__1);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 0, v___x_1699_);
v___x_1701_ = v___x_1697_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___x_1699_);
lean_ctor_set_uint64(v_reuseFailAlloc_1707_, sizeof(void*)*1, v_tid_1695_);
v___x_1701_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
lean_object* v___x_1703_; 
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 4, v___x_1701_);
v___x_1703_ = v___x_1693_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v_env_1683_);
lean_ctor_set(v_reuseFailAlloc_1706_, 1, v_nextMacroScope_1684_);
lean_ctor_set(v_reuseFailAlloc_1706_, 2, v_ngen_1685_);
lean_ctor_set(v_reuseFailAlloc_1706_, 3, v_auxDeclNGen_1686_);
lean_ctor_set(v_reuseFailAlloc_1706_, 4, v___x_1701_);
lean_ctor_set(v_reuseFailAlloc_1706_, 5, v_cache_1687_);
lean_ctor_set(v_reuseFailAlloc_1706_, 6, v_recordedDeps_1688_);
lean_ctor_set(v_reuseFailAlloc_1706_, 7, v_messages_1689_);
lean_ctor_set(v_reuseFailAlloc_1706_, 8, v_infoState_1690_);
lean_ctor_set(v_reuseFailAlloc_1706_, 9, v_snapshotTasks_1691_);
v___x_1703_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
lean_object* v___x_1704_; uint8_t v_tag_1705_; 
v___x_1704_ = lean_st_ref_put(v___y_1676_, v___x_1703_);
v_tag_1705_ = 0;
struct lean_results_1 _res = {v_traces_1680_, v_tag_1705_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg___boxed(lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v_res_1713_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(v___y_1711_);
v_res_1713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1713_, 0, _res.v0);
}
lean_dec(v___y_1711_);
return v_res_1713_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2(lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(v___y_1719_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___boxed(lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2(v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
lean_dec(v___y_1726_);
lean_dec_ref(v___y_1725_);
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
return v_res_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___lam__0(lean_object* v_x_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v___x_1739_; 
lean_inc(v___y_1733_);
lean_inc_ref(v___y_1732_);
v___x_1739_ = lean_apply_7(v_x_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1739_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1739_);
lean_dec_ref(v___x_1739_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___lam__0___boxed(lean_object* v_x_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
lean_object* v_res_1748_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___lam__0(v_x_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
v_res_1748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1748_, 0, _res.v0);
}
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
return v_res_1748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg(lean_object* v_mvarId_1749_, lean_object* v_x_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
lean_object* v___f_1758_; lean_object* v___y_1759_; uint8_t v___y_1760_; 
lean_inc(v___y_1752_);
lean_inc_ref(v___y_1751_);
v___f_1758_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1758_, 0, v_x_1750_);
lean_closure_set(v___f_1758_, 1, v___y_1751_);
lean_closure_set(v___f_1758_, 2, v___y_1752_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1749_, v___f_1758_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
if (v___y_1760_ == 0)
{
struct lean_results_1 _res = {v___y_1759_, v___y_1760_};
return _res;
}
else
{
uint8_t v_tag_1761_; 
v_tag_1761_ = 1;
struct lean_results_1 _res = {v___y_1759_, v_tag_1761_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg___boxed(lean_object* v_mvarId_1762_, lean_object* v_x_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg(v_mvarId_1762_, v_x_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec(v___y_1765_);
lean_dec_ref(v___y_1764_);
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4(lean_object* v_00_u03b1_1772_, lean_object* v_mvarId_1773_, lean_object* v_x_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg(v_mvarId_1773_, v_x_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___boxed(lean_object* v_00_u03b1_1784_, lean_object* v_mvarId_1785_, lean_object* v_x_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_){
_start:
{
lean_object* v_res_1794_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4(v_00_u03b1_1784_, v_mvarId_1785_, v_x_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_);
v_res_1794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1794_, 0, _res.v0);
}
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
return v_res_1794_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1796_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__0));
v___x_1797_ = l_Lean_stringToMessageData(v___x_1796_);
return v___x_1797_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0(lean_object* v_a_1798_, lean_object* v_x_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; uint8_t v_tag_1811_; 
v___x_1807_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___closed__1);
v___x_1808_ = lean_unsigned_to_nat(30u);
v___x_1809_ = l_Lean_inlineExprTrailing(v_a_1798_, v___x_1808_);
v___x_1810_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1810_, 0, v___x_1807_);
lean_ctor_set(v___x_1810_, 1, v___x_1809_);
v_tag_1811_ = 0;
struct lean_results_1 _res = {v___x_1810_, v_tag_1811_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___boxed(lean_object* v_a_1812_, lean_object* v_x_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v_res_1821_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0(v_a_1812_, v_x_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec(v___y_1817_);
lean_dec_ref(v___y_1816_);
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec_ref(v_x_1813_);
return v_res_1821_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__7(lean_object* v_e_1822_){
_start:
{
if (lean_ptr_tag(v_e_1822_) == 0)
{
uint8_t v___x_1823_; 
v___x_1823_ = 2;
return v___x_1823_;
}
else
{
uint8_t v___x_1824_; 
v___x_1824_ = 0;
return v___x_1824_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__7___boxed(lean_object* v_e_1825_){
_start:
{
uint8_t v_res_1826_; lean_object* v_r_1827_; 
v_res_1826_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__7(v_e_1825_);
lean_dec_ref(v_e_1825_);
v_r_1827_ = lean_box(v_res_1826_);
return v_r_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(lean_object* v_opts_1828_, lean_object* v_opt_1829_){
_start:
{
lean_object* v_name_1830_; lean_object* v_defValue_1831_; lean_object* v_map_1832_; lean_object* v___x_1833_; 
v_name_1830_ = lean_ctor_get(v_opt_1829_, 0);
v_defValue_1831_ = lean_ctor_get(v_opt_1829_, 1);
v_map_1832_ = lean_ctor_get(v_opts_1828_, 0);
v___x_1833_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1832_, v_name_1830_);
if (!lean_is_scalar(v___x_1833_))
{
lean_object* v_val_1834_; 
v_val_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_val_1834_);
lean_dec_ref_known(v___x_1833_, 1);
if (lean_obj_tag(v_val_1834_) == 3)
{
lean_object* v_v_1835_; 
v_v_1835_ = lean_ctor_get(v_val_1834_, 0);
lean_inc(v_v_1835_);
lean_dec_ref_known(v_val_1834_, 1);
return v_v_1835_;
}
else
{
lean_dec(v_val_1834_);
lean_inc(v_defValue_1831_);
return v_defValue_1831_;
}
}
else
{
lean_inc(v_defValue_1831_);
return v_defValue_1831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8___boxed(lean_object* v_opts_1836_, lean_object* v_opt_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(v_opts_1836_, v_opt_1837_);
lean_dec_ref(v_opt_1837_);
lean_dec_ref(v_opts_1836_);
return v_res_1838_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(lean_object* v_x_1839_){
_start:
{
if (lean_ptr_tag(v_x_1839_) == 0)
{
lean_object* v_a_1841_; uint8_t v_tag_1842_; 
v_a_1841_ = lean_ctor_get(v_x_1839_, 0);
v_tag_1842_ = 1;
lean_inc(v_a_1841_);
struct lean_results_1 _res = {v_a_1841_, v_tag_1842_};
return _res;
}
else
{
lean_object* v_a_1843_; uint8_t v_tag_1844_; 
v_a_1843_ = lean_ctor_get(v_x_1839_, 0);
v_tag_1844_ = 0;
lean_inc(v_a_1843_);
struct lean_results_1 _res = {v_a_1843_, v_tag_1844_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg___boxed(lean_object* v_x_1845_, lean_object* v___y_1846_){
_start:
{
lean_object* v_res_1847_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(v_x_1845_);
v_res_1847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1847_, 0, _res.v0);
}
lean_dec_ref(v_x_1845_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5_spec__9(size_t v_sz_1848_, size_t v_i_1849_, lean_object* v_bs_1850_){
_start:
{
uint8_t v___x_1851_; 
v___x_1851_ = lean_usize_dec_lt(v_i_1849_, v_sz_1848_);
if (v___x_1851_ == 0)
{
return v_bs_1850_;
}
else
{
lean_object* v_v_1852_; lean_object* v_msg_1853_; lean_object* v___x_1854_; lean_object* v_bs_x27_1855_; size_t v___x_1856_; size_t v___x_1857_; lean_object* v___x_1858_; 
v_v_1852_ = lean_array_uget_borrowed(v_bs_1850_, v_i_1849_);
v_msg_1853_ = lean_ctor_get(v_v_1852_, 1);
lean_inc_ref(v_msg_1853_);
v___x_1854_ = lean_unsigned_to_nat(0u);
v_bs_x27_1855_ = lean_array_uset(v_bs_1850_, v_i_1849_, v___x_1854_);
v___x_1856_ = ((size_t)1ULL);
v___x_1857_ = lean_usize_add(v_i_1849_, v___x_1856_);
v___x_1858_ = lean_array_uset(v_bs_x27_1855_, v_i_1849_, v_msg_1853_);
v_i_1849_ = v___x_1857_;
v_bs_1850_ = v___x_1858_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5_spec__9___boxed(lean_object* v_sz_1860_, lean_object* v_i_1861_, lean_object* v_bs_1862_){
_start:
{
size_t v_sz_boxed_1863_; size_t v_i_boxed_1864_; lean_object* v_res_1865_; 
v_sz_boxed_1863_ = lean_unbox_usize(v_sz_1860_);
lean_dec(v_sz_1860_);
v_i_boxed_1864_ = lean_unbox_usize(v_i_1861_);
lean_dec(v_i_1861_);
v_res_1865_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5_spec__9(v_sz_boxed_1863_, v_i_boxed_1864_, v_bs_1862_);
return v_res_1865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg(lean_object* v_oldTraces_1866_, lean_object* v_data_1867_, lean_object* v_ref_1868_, lean_object* v_msg_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_toCold_1875_; lean_object* v_currRecDepth_1876_; lean_object* v_ref_1877_; uint16_t v_optionFlags_1878_; uint8_t v_suppressElabErrors_1879_; uint8_t v_checkDeprecated_1880_; uint8_t v_isRecordingDeps_1881_; lean_object* v_ref_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v_traceState_1885_; lean_object* v_traces_1886_; lean_object* v___x_1887_; size_t v_sz_1888_; size_t v___x_1889_; lean_object* v___x_1890_; lean_object* v_msg_1891_; lean_object* v___y_1892_; uint8_t v___y_1893_; lean_object* v___x_1894_; lean_object* v_traceState_1895_; lean_object* v_env_1896_; lean_object* v_nextMacroScope_1897_; lean_object* v_ngen_1898_; lean_object* v_auxDeclNGen_1899_; lean_object* v_cache_1900_; lean_object* v_recordedDeps_1901_; lean_object* v_messages_1902_; lean_object* v_infoState_1903_; lean_object* v_snapshotTasks_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1925_; 
v_toCold_1875_ = lean_ctor_get(v___y_1872_, 0);
v_currRecDepth_1876_ = lean_ctor_get(v___y_1872_, 1);
v_ref_1877_ = lean_ctor_get(v___y_1872_, 2);
v_optionFlags_1878_ = lean_ctor_get_uint16(v___y_1872_, sizeof(void*)*3);
v_suppressElabErrors_1879_ = lean_ctor_get_uint8(v___y_1872_, sizeof(void*)*3 + 2);
v_checkDeprecated_1880_ = lean_ctor_get_uint8(v___y_1872_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1881_ = lean_ctor_get_uint8(v___y_1872_, sizeof(void*)*3 + 4);
v_ref_1882_ = l_Lean_replaceRef(v_ref_1868_, v_ref_1877_);
lean_inc(v_currRecDepth_1876_);
lean_inc_ref(v_toCold_1875_);
v___x_1883_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1883_, 0, v_toCold_1875_);
lean_ctor_set(v___x_1883_, 1, v_currRecDepth_1876_);
lean_ctor_set(v___x_1883_, 2, v_ref_1882_);
lean_ctor_set_uint16(v___x_1883_, sizeof(void*)*3, v_optionFlags_1878_);
lean_ctor_set_uint8(v___x_1883_, sizeof(void*)*3 + 2, v_suppressElabErrors_1879_);
lean_ctor_set_uint8(v___x_1883_, sizeof(void*)*3 + 3, v_checkDeprecated_1880_);
lean_ctor_set_uint8(v___x_1883_, sizeof(void*)*3 + 4, v_isRecordingDeps_1881_);
v___x_1884_ = lean_st_ref_get(v___y_1873_);
v_traceState_1885_ = lean_ctor_get(v___x_1884_, 4);
lean_inc_ref(v_traceState_1885_);
lean_dec(v___x_1884_);
v_traces_1886_ = lean_ctor_get(v_traceState_1885_, 0);
lean_inc_ref(v_traces_1886_);
lean_dec_ref(v_traceState_1885_);
v___x_1887_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1886_);
lean_dec_ref(v_traces_1886_);
v_sz_1888_ = lean_array_size(v___x_1887_);
v___x_1889_ = ((size_t)0ULL);
v___x_1890_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5_spec__9(v_sz_1888_, v___x_1889_, v___x_1887_);
v_msg_1891_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1891_, 0, v_data_1867_);
lean_ctor_set(v_msg_1891_, 1, v_msg_1869_);
lean_ctor_set(v_msg_1891_, 2, v___x_1890_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0_spec__0(v_msg_1891_, v___y_1870_, v___y_1871_, v___x_1883_, v___y_1873_);
v___y_1892_ = _res.v0;
v___y_1893_ = _res.v1;
}
lean_dec_ref_known(v___x_1883_, 3);
v___x_1894_ = lean_st_ref_take(v___y_1873_);
v_traceState_1895_ = lean_ctor_get(v___x_1894_, 4);
v_env_1896_ = lean_ctor_get(v___x_1894_, 0);
v_nextMacroScope_1897_ = lean_ctor_get(v___x_1894_, 1);
v_ngen_1898_ = lean_ctor_get(v___x_1894_, 2);
v_auxDeclNGen_1899_ = lean_ctor_get(v___x_1894_, 3);
v_cache_1900_ = lean_ctor_get(v___x_1894_, 5);
v_recordedDeps_1901_ = lean_ctor_get(v___x_1894_, 6);
v_messages_1902_ = lean_ctor_get(v___x_1894_, 7);
v_infoState_1903_ = lean_ctor_get(v___x_1894_, 8);
v_snapshotTasks_1904_ = lean_ctor_get(v___x_1894_, 9);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1906_ = v___x_1894_;
v_isShared_1907_ = v_isSharedCheck_1925_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_snapshotTasks_1904_);
lean_inc(v_infoState_1903_);
lean_inc(v_messages_1902_);
lean_inc(v_recordedDeps_1901_);
lean_inc(v_cache_1900_);
lean_inc(v_traceState_1895_);
lean_inc(v_auxDeclNGen_1899_);
lean_inc(v_ngen_1898_);
lean_inc(v_nextMacroScope_1897_);
lean_inc(v_env_1896_);
lean_dec(v___x_1894_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1925_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
uint64_t v_tid_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1923_; 
v_tid_1908_ = lean_ctor_get_uint64(v_traceState_1895_, sizeof(void*)*1);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_traceState_1895_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; 
v_unused_1924_ = lean_ctor_get(v_traceState_1895_, 0);
lean_dec(v_unused_1924_);
v___x_1910_ = v_traceState_1895_;
v_isShared_1911_ = v_isSharedCheck_1923_;
goto v_resetjp_1909_;
}
else
{
lean_dec(v_traceState_1895_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1923_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1916_; 
v___x_1912_ = lean_box(0);
v___x_1913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1913_, 0, v_ref_1868_);
lean_ctor_set(v___x_1913_, 1, v___y_1892_);
v___x_1914_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1866_, v___x_1913_);
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 0, v___x_1914_);
v___x_1916_ = v___x_1910_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1914_);
lean_ctor_set_uint64(v_reuseFailAlloc_1922_, sizeof(void*)*1, v_tid_1908_);
v___x_1916_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1918_; 
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 4, v___x_1916_);
v___x_1918_ = v___x_1906_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_env_1896_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v_nextMacroScope_1897_);
lean_ctor_set(v_reuseFailAlloc_1921_, 2, v_ngen_1898_);
lean_ctor_set(v_reuseFailAlloc_1921_, 3, v_auxDeclNGen_1899_);
lean_ctor_set(v_reuseFailAlloc_1921_, 4, v___x_1916_);
lean_ctor_set(v_reuseFailAlloc_1921_, 5, v_cache_1900_);
lean_ctor_set(v_reuseFailAlloc_1921_, 6, v_recordedDeps_1901_);
lean_ctor_set(v_reuseFailAlloc_1921_, 7, v_messages_1902_);
lean_ctor_set(v_reuseFailAlloc_1921_, 8, v_infoState_1903_);
lean_ctor_set(v_reuseFailAlloc_1921_, 9, v_snapshotTasks_1904_);
v___x_1918_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1919_; uint8_t v_tag_1920_; 
v___x_1919_ = lean_st_ref_put(v___y_1873_, v___x_1918_);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___x_1912_, v_tag_1920_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg___boxed(lean_object* v_oldTraces_1926_, lean_object* v_data_1927_, lean_object* v_ref_1928_, lean_object* v_msg_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg(v_oldTraces_1926_, v_data_1927_, v_ref_1928_, v_msg_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v_res_1935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1935_, 0, _res.v0);
}
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
return v_res_1935_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1937_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__0));
v___x_1938_ = l_Lean_stringToMessageData(v___x_1937_);
return v___x_1938_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3(lean_object* v_cls_1939_, uint8_t v_collapsed_1940_, lean_object* v_tag_1941_, lean_object* v_opts_1942_, uint8_t v_clsEnabled_1943_, lean_object* v_oldTraces_1944_, lean_object* v_msg_1945_, lean_object* v_resStartStop_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_){
_start:
{
lean_object* v_fst_1954_; lean_object* v_snd_1955_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v_data_1959_; lean_object* v_fst_1964_; lean_object* v_snd_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; lean_object* v___y_1969_; lean_object* v_a_1970_; uint8_t v___y_1985_; double v___y_2018_; 
v_fst_1954_ = lean_ctor_get(v_resStartStop_1946_, 0);
lean_inc(v_fst_1954_);
v_snd_1955_ = lean_ctor_get(v_resStartStop_1946_, 1);
lean_inc(v_snd_1955_);
lean_dec_ref(v_resStartStop_1946_);
v_fst_1964_ = lean_ctor_get(v_snd_1955_, 0);
lean_inc(v_fst_1964_);
v_snd_1965_ = lean_ctor_get(v_snd_1955_, 1);
lean_inc(v_snd_1965_);
lean_dec(v_snd_1955_);
v___x_1966_ = l_Lean_trace_profiler;
v___x_1967_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_opts_1942_, v___x_1966_);
if (v___x_1967_ == 0)
{
v___y_1985_ = v___x_1967_;
goto v___jp_1984_;
}
else
{
lean_object* v___x_2023_; uint8_t v___x_2024_; 
v___x_2023_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2024_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_opts_1942_, v___x_2023_);
if (v___x_2024_ == 0)
{
lean_object* v___x_2025_; lean_object* v___x_2026_; double v___x_2027_; double v___x_2028_; double v___x_2029_; 
v___x_2025_ = l_Lean_trace_profiler_threshold;
v___x_2026_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(v_opts_1942_, v___x_2025_);
v___x_2027_ = lean_float_of_nat(v___x_2026_);
lean_dec(v___x_2026_);
v___x_2028_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2029_ = lean_float_div(v___x_2027_, v___x_2028_);
v___y_2018_ = v___x_2029_;
goto v___jp_2017_;
}
else
{
lean_object* v___x_2030_; lean_object* v___x_2031_; double v___x_2032_; 
v___x_2030_ = l_Lean_trace_profiler_threshold;
v___x_2031_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(v_opts_1942_, v___x_2030_);
v___x_2032_ = lean_float_of_nat(v___x_2031_);
lean_dec(v___x_2031_);
v___y_2018_ = v___x_2032_;
goto v___jp_2017_;
}
}
v___jp_1956_:
{
lean_object* v___y_1960_; uint8_t v___y_1961_; 
lean_inc(v___y_1957_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg(v_oldTraces_1944_, v_data_1959_, v___y_1957_, v___y_1958_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_);
v___y_1960_ = _res.v0;
v___y_1961_ = _res.v1;
}
if (v___y_1961_ == 0)
{
lean_object* v___y_1962_; uint8_t v___y_1963_; 
lean_dec(v___y_1960_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(v_fst_1954_);
v___y_1962_ = _res.v0;
v___y_1963_ = _res.v1;
}
lean_dec(v_fst_1954_);
struct lean_results_1 _res = {v___y_1962_, v___y_1963_};
return _res;
}
else
{
lean_dec(v_fst_1954_);
struct lean_results_1 _res = {v___y_1960_, v___y_1961_};
return _res;
}
}
v___jp_1968_:
{
uint8_t v_result_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; double v___x_1974_; lean_object* v_data_1975_; 
v_result_1971_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__7(v_fst_1954_);
v___x_1972_ = lean_box(v_result_1971_);
v___x_1973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
v___x_1974_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1941_);
lean_inc_ref(v___x_1973_);
lean_inc(v_cls_1939_);
v_data_1975_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1975_, 0, v_cls_1939_);
lean_ctor_set(v_data_1975_, 1, v___x_1973_);
lean_ctor_set(v_data_1975_, 2, v_tag_1941_);
lean_ctor_set_float(v_data_1975_, sizeof(void*)*3, v___x_1974_);
lean_ctor_set_float(v_data_1975_, sizeof(void*)*3 + 8, v___x_1974_);
lean_ctor_set_uint8(v_data_1975_, sizeof(void*)*3 + 16, v_collapsed_1940_);
if (v___x_1967_ == 0)
{
lean_dec_ref_known(v___x_1973_, 1);
lean_dec(v_snd_1965_);
lean_dec(v_fst_1964_);
lean_dec_ref(v_tag_1941_);
lean_dec(v_cls_1939_);
v___y_1957_ = v___y_1969_;
v___y_1958_ = v_a_1970_;
v_data_1959_ = v_data_1975_;
goto v___jp_1956_;
}
else
{
lean_object* v_data_1976_; double v___x_1977_; double v___x_1978_; 
lean_dec_ref_known(v_data_1975_, 3);
v_data_1976_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1976_, 0, v_cls_1939_);
lean_ctor_set(v_data_1976_, 1, v___x_1973_);
lean_ctor_set(v_data_1976_, 2, v_tag_1941_);
v___x_1977_ = lean_unbox_float(v_fst_1964_);
lean_dec(v_fst_1964_);
lean_ctor_set_float(v_data_1976_, sizeof(void*)*3, v___x_1977_);
v___x_1978_ = lean_unbox_float(v_snd_1965_);
lean_dec(v_snd_1965_);
lean_ctor_set_float(v_data_1976_, sizeof(void*)*3 + 8, v___x_1978_);
lean_ctor_set_uint8(v_data_1976_, sizeof(void*)*3 + 16, v_collapsed_1940_);
v___y_1957_ = v___y_1969_;
v___y_1958_ = v_a_1970_;
v_data_1959_ = v_data_1976_;
goto v___jp_1956_;
}
}
v___jp_1979_:
{
lean_object* v_ref_1980_; lean_object* v___x_1981_; 
v_ref_1980_ = lean_ctor_get(v___y_1951_, 2);
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1951_);
lean_inc(v___y_1950_);
lean_inc_ref(v___y_1949_);
lean_inc(v___y_1948_);
lean_inc_ref(v___y_1947_);
lean_inc(v_fst_1954_);
v___x_1981_ = lean_apply_8(v_msg_1945_, v_fst_1954_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, lean_box(0));
if (lean_ptr_tag(v___x_1981_) == 0)
{
lean_object* v_a_1982_; 
v_a_1982_ = lean_ctor_get(v___x_1981_, 0);
lean_inc(v_a_1982_);
lean_dec_ref_known(v___x_1981_, 1);
v___y_1969_ = v_ref_1980_;
v_a_1970_ = v_a_1982_;
goto v___jp_1968_;
}
else
{
lean_object* v___x_1983_; 
lean_dec_ref_known(v___x_1981_, 1);
v___x_1983_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1);
v___y_1969_ = v_ref_1980_;
v_a_1970_ = v___x_1983_;
goto v___jp_1968_;
}
}
v___jp_1984_:
{
if (v_clsEnabled_1943_ == 0)
{
if (v___y_1985_ == 0)
{
lean_object* v___x_1986_; lean_object* v_traceState_1987_; lean_object* v_env_1988_; lean_object* v_nextMacroScope_1989_; lean_object* v_ngen_1990_; lean_object* v_auxDeclNGen_1991_; lean_object* v_cache_1992_; lean_object* v_recordedDeps_1993_; lean_object* v_messages_1994_; lean_object* v_infoState_1995_; lean_object* v_snapshotTasks_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2016_; 
lean_dec(v_snd_1965_);
lean_dec(v_fst_1964_);
lean_dec_ref(v_msg_1945_);
lean_dec_ref(v_tag_1941_);
lean_dec(v_cls_1939_);
v___x_1986_ = lean_st_ref_take(v___y_1952_);
v_traceState_1987_ = lean_ctor_get(v___x_1986_, 4);
v_env_1988_ = lean_ctor_get(v___x_1986_, 0);
v_nextMacroScope_1989_ = lean_ctor_get(v___x_1986_, 1);
v_ngen_1990_ = lean_ctor_get(v___x_1986_, 2);
v_auxDeclNGen_1991_ = lean_ctor_get(v___x_1986_, 3);
v_cache_1992_ = lean_ctor_get(v___x_1986_, 5);
v_recordedDeps_1993_ = lean_ctor_get(v___x_1986_, 6);
v_messages_1994_ = lean_ctor_get(v___x_1986_, 7);
v_infoState_1995_ = lean_ctor_get(v___x_1986_, 8);
v_snapshotTasks_1996_ = lean_ctor_get(v___x_1986_, 9);
v_isSharedCheck_2016_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2016_ == 0)
{
v___x_1998_ = v___x_1986_;
v_isShared_1999_ = v_isSharedCheck_2016_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_snapshotTasks_1996_);
lean_inc(v_infoState_1995_);
lean_inc(v_messages_1994_);
lean_inc(v_recordedDeps_1993_);
lean_inc(v_cache_1992_);
lean_inc(v_traceState_1987_);
lean_inc(v_auxDeclNGen_1991_);
lean_inc(v_ngen_1990_);
lean_inc(v_nextMacroScope_1989_);
lean_inc(v_env_1988_);
lean_dec(v___x_1986_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2016_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
uint64_t v_tid_2000_; lean_object* v_traces_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2015_; 
v_tid_2000_ = lean_ctor_get_uint64(v_traceState_1987_, sizeof(void*)*1);
v_traces_2001_ = lean_ctor_get(v_traceState_1987_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_traceState_1987_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2003_ = v_traceState_1987_;
v_isShared_2004_ = v_isSharedCheck_2015_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_traces_2001_);
lean_dec(v_traceState_1987_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2015_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2005_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1944_, v_traces_2001_);
lean_dec_ref(v_traces_2001_);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 0, v___x_2005_);
v___x_2007_ = v___x_2003_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2005_);
lean_ctor_set_uint64(v_reuseFailAlloc_2014_, sizeof(void*)*1, v_tid_2000_);
v___x_2007_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
lean_object* v___x_2009_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 4, v___x_2007_);
v___x_2009_ = v___x_1998_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_env_1988_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_nextMacroScope_1989_);
lean_ctor_set(v_reuseFailAlloc_2013_, 2, v_ngen_1990_);
lean_ctor_set(v_reuseFailAlloc_2013_, 3, v_auxDeclNGen_1991_);
lean_ctor_set(v_reuseFailAlloc_2013_, 4, v___x_2007_);
lean_ctor_set(v_reuseFailAlloc_2013_, 5, v_cache_1992_);
lean_ctor_set(v_reuseFailAlloc_2013_, 6, v_recordedDeps_1993_);
lean_ctor_set(v_reuseFailAlloc_2013_, 7, v_messages_1994_);
lean_ctor_set(v_reuseFailAlloc_2013_, 8, v_infoState_1995_);
lean_ctor_set(v_reuseFailAlloc_2013_, 9, v_snapshotTasks_1996_);
v___x_2009_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
lean_object* v___x_2010_; lean_object* v___y_2011_; uint8_t v___y_2012_; 
v___x_2010_ = lean_st_ref_put(v___y_1952_, v___x_2009_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(v_fst_1954_);
v___y_2011_ = _res.v0;
v___y_2012_ = _res.v1;
}
lean_dec(v_fst_1954_);
struct lean_results_1 _res = {v___y_2011_, v___y_2012_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1979_;
}
}
else
{
goto v___jp_1979_;
}
}
v___jp_2017_:
{
double v___x_2019_; double v___x_2020_; double v___x_2021_; uint8_t v___x_2022_; 
v___x_2019_ = lean_unbox_float(v_snd_1965_);
v___x_2020_ = lean_unbox_float(v_fst_1964_);
v___x_2021_ = lean_float_sub(v___x_2019_, v___x_2020_);
v___x_2022_ = lean_float_decLt(v___y_2018_, v___x_2021_);
v___y_1985_ = v___x_2022_;
goto v___jp_1984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___boxed(lean_object* v_cls_2033_, lean_object* v_collapsed_2034_, lean_object* v_tag_2035_, lean_object* v_opts_2036_, lean_object* v_clsEnabled_2037_, lean_object* v_oldTraces_2038_, lean_object* v_msg_2039_, lean_object* v_resStartStop_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
uint8_t v_collapsed_boxed_2048_; uint8_t v_clsEnabled_boxed_2049_; lean_object* v_res_2050_; 
v_collapsed_boxed_2048_ = lean_unbox(v_collapsed_2034_);
v_clsEnabled_boxed_2049_ = lean_unbox(v_clsEnabled_2037_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3(v_cls_2033_, v_collapsed_boxed_2048_, v_tag_2035_, v_opts_2036_, v_clsEnabled_boxed_2049_, v_oldTraces_2038_, v_msg_2039_, v_resStartStop_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
v_res_2050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2050_, 0, _res.v0);
}
lean_dec(v___y_2046_);
lean_dec_ref(v___y_2045_);
lean_dec(v___y_2044_);
lean_dec_ref(v___y_2043_);
lean_dec(v___y_2042_);
lean_dec_ref(v___y_2041_);
lean_dec_ref(v_opts_2036_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13_spec__15___redArg(lean_object* v_x_2051_, lean_object* v_x_2052_, lean_object* v_x_2053_, lean_object* v_x_2054_){
_start:
{
lean_object* v_ks_2055_; lean_object* v_vs_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2080_; 
v_ks_2055_ = lean_ctor_get(v_x_2051_, 0);
v_vs_2056_ = lean_ctor_get(v_x_2051_, 1);
v_isSharedCheck_2080_ = !lean_is_exclusive(v_x_2051_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_2058_ = v_x_2051_;
v_isShared_2059_ = v_isSharedCheck_2080_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_vs_2056_);
lean_inc(v_ks_2055_);
lean_dec(v_x_2051_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2080_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2060_; uint8_t v___x_2061_; 
v___x_2060_ = lean_array_get_size(v_ks_2055_);
v___x_2061_ = lean_nat_dec_lt(v_x_2052_, v___x_2060_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2065_; 
lean_dec(v_x_2052_);
v___x_2062_ = lean_array_push(v_ks_2055_, v_x_2053_);
v___x_2063_ = lean_array_push(v_vs_2056_, v_x_2054_);
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 1, v___x_2063_);
lean_ctor_set(v___x_2058_, 0, v___x_2062_);
v___x_2065_ = v___x_2058_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_2062_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_2063_);
v___x_2065_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
return v___x_2065_;
}
}
else
{
lean_object* v_k_x27_2067_; uint8_t v___x_2068_; 
v_k_x27_2067_ = lean_array_fget_borrowed(v_ks_2055_, v_x_2052_);
v___x_2068_ = l_Lean_instBEqMVarId_beq(v_x_2053_, v_k_x27_2067_);
if (v___x_2068_ == 0)
{
lean_object* v___x_2070_; 
if (v_isShared_2059_ == 0)
{
v___x_2070_ = v___x_2058_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v_ks_2055_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v_vs_2056_);
v___x_2070_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2071_ = lean_unsigned_to_nat(1u);
v___x_2072_ = lean_nat_add(v_x_2052_, v___x_2071_);
lean_dec(v_x_2052_);
v_x_2051_ = v___x_2070_;
v_x_2052_ = v___x_2072_;
goto _start;
}
}
else
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2078_; 
v___x_2075_ = lean_array_fset(v_ks_2055_, v_x_2052_, v_x_2053_);
v___x_2076_ = lean_array_fset(v_vs_2056_, v_x_2052_, v_x_2054_);
lean_dec(v_x_2052_);
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 1, v___x_2076_);
lean_ctor_set(v___x_2058_, 0, v___x_2075_);
v___x_2078_ = v___x_2058_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2075_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v___x_2076_);
v___x_2078_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
return v___x_2078_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13___redArg(lean_object* v_n_2081_, lean_object* v_k_2082_, lean_object* v_v_2083_){
_start:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2084_ = lean_unsigned_to_nat(0u);
v___x_2085_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13_spec__15___redArg(v_n_2081_, v___x_2084_, v_k_2082_, v_v_2083_);
return v___x_2085_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_2086_; 
v___x_2086_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(lean_object* v_x_2087_, size_t v_x_2088_, size_t v_x_2089_, lean_object* v_x_2090_, lean_object* v_x_2091_){
_start:
{
if (lean_ptr_tag(v_x_2087_) == 0)
{
lean_object* v_es_2092_; size_t v___x_2093_; size_t v___x_2094_; lean_object* v_j_2095_; lean_object* v___x_2096_; uint8_t v___x_2097_; 
v_es_2092_ = lean_ctor_get(v_x_2087_, 0);
v___x_2093_ = ((size_t)31ULL);
v___x_2094_ = lean_usize_land(v_x_2088_, v___x_2093_);
v_j_2095_ = lean_usize_to_nat(v___x_2094_);
v___x_2096_ = lean_array_get_size(v_es_2092_);
v___x_2097_ = lean_nat_dec_lt(v_j_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_dec(v_j_2095_);
lean_dec(v_x_2091_);
lean_dec(v_x_2090_);
return v_x_2087_;
}
else
{
lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2137_; 
lean_inc_ref(v_es_2092_);
v_isSharedCheck_2137_ = !lean_is_exclusive(v_x_2087_);
if (v_isSharedCheck_2137_ == 0)
{
lean_object* v_unused_2138_; 
v_unused_2138_ = lean_ctor_get(v_x_2087_, 0);
lean_dec(v_unused_2138_);
v___x_2099_ = v_x_2087_;
v_isShared_2100_ = v_isSharedCheck_2137_;
goto v_resetjp_2098_;
}
else
{
lean_dec(v_x_2087_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2137_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v_xs_2101_; lean_object* v_v_2102_; lean_object* v___x_2103_; lean_object* v_xs_x27_2104_; lean_object* v___y_2106_; 
v_xs_2101_ = lean_ensure_exclusive_array(v_es_2092_);
v_v_2102_ = lean_array_fget_borrowed(v_xs_2101_, v_j_2095_);
v___x_2103_ = lean_box(0);
v_xs_x27_2104_ = lean_array_fset_exclusive_no_dec(v_xs_2101_, v_j_2095_, v___x_2103_);
switch(lean_obj_tag(v_v_2102_))
{
case 0:
{
lean_object* v_key_2111_; lean_object* v_val_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2122_; 
v_key_2111_ = lean_ctor_get(v_v_2102_, 0);
v_val_2112_ = lean_ctor_get(v_v_2102_, 1);
v_isSharedCheck_2122_ = !lean_is_exclusive(v_v_2102_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2114_ = v_v_2102_;
v_isShared_2115_ = v_isSharedCheck_2122_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_val_2112_);
lean_inc(v_key_2111_);
lean_dec(v_v_2102_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2122_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
uint8_t v___x_2116_; 
v___x_2116_ = l_Lean_instBEqMVarId_beq(v_x_2090_, v_key_2111_);
if (v___x_2116_ == 0)
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_del_object(v___x_2114_);
v___x_2117_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2111_, v_val_2112_, v_x_2090_, v_x_2091_);
v___x_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
v___y_2106_ = v___x_2118_;
goto v___jp_2105_;
}
else
{
lean_object* v___x_2120_; 
lean_dec(v_val_2112_);
lean_dec(v_key_2111_);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 1, v_x_2091_);
lean_ctor_set(v___x_2114_, 0, v_x_2090_);
v___x_2120_ = v___x_2114_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_x_2090_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_x_2091_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
v___y_2106_ = v___x_2120_;
goto v___jp_2105_;
}
}
}
}
case 1:
{
lean_object* v_node_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2135_; 
v_node_2123_ = lean_ctor_get(v_v_2102_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_v_2102_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2125_ = v_v_2102_;
v_isShared_2126_ = v_isSharedCheck_2135_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_node_2123_);
lean_dec(v_v_2102_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2135_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
size_t v___x_2127_; size_t v___x_2128_; size_t v___x_2129_; size_t v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2133_; 
v___x_2127_ = ((size_t)5ULL);
v___x_2128_ = lean_usize_shift_right(v_x_2088_, v___x_2127_);
v___x_2129_ = ((size_t)1ULL);
v___x_2130_ = lean_usize_add(v_x_2089_, v___x_2129_);
v___x_2131_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(v_node_2123_, v___x_2128_, v___x_2130_, v_x_2090_, v_x_2091_);
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v___x_2131_);
v___x_2133_ = v___x_2125_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v___x_2131_);
v___x_2133_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
v___y_2106_ = v___x_2133_;
goto v___jp_2105_;
}
}
}
case 2:
{
lean_object* v___x_2136_; 
v___x_2136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2136_, 0, v_x_2090_);
lean_ctor_set(v___x_2136_, 1, v_x_2091_);
v___y_2106_ = v___x_2136_;
goto v___jp_2105_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2105_:
{
lean_object* v___x_2107_; lean_object* v___x_2109_; 
v___x_2107_ = lean_array_fset(v_xs_x27_2104_, v_j_2095_, v___y_2106_);
lean_dec(v_j_2095_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 0, v___x_2107_);
v___x_2109_ = v___x_2099_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v___x_2107_);
v___x_2109_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
return v___x_2109_;
}
}
}
}
}
else
{
lean_object* v_ks_2139_; lean_object* v_vs_2140_; lean_object* v___x_2142_; uint8_t v_isShared_2143_; uint8_t v_isSharedCheck_2158_; 
v_ks_2139_ = lean_ctor_get(v_x_2087_, 0);
v_vs_2140_ = lean_ctor_get(v_x_2087_, 1);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_x_2087_);
if (v_isSharedCheck_2158_ == 0)
{
v___x_2142_ = v_x_2087_;
v_isShared_2143_ = v_isSharedCheck_2158_;
goto v_resetjp_2141_;
}
else
{
lean_inc(v_vs_2140_);
lean_inc(v_ks_2139_);
lean_dec(v_x_2087_);
v___x_2142_ = lean_box(0);
v_isShared_2143_ = v_isSharedCheck_2158_;
goto v_resetjp_2141_;
}
v_resetjp_2141_:
{
lean_object* v___x_2145_; 
if (v_isShared_2143_ == 0)
{
v___x_2145_ = v___x_2142_;
goto v_reusejp_2144_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v_ks_2139_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_vs_2140_);
v___x_2145_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2144_;
}
v_reusejp_2144_:
{
lean_object* v_newNode_2146_; size_t v___x_2147_; uint8_t v___x_2148_; 
v_newNode_2146_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13___redArg(v___x_2145_, v_x_2090_, v_x_2091_);
v___x_2147_ = ((size_t)7ULL);
v___x_2148_ = lean_usize_dec_le(v___x_2147_, v_x_2089_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2149_; lean_object* v___x_2150_; uint8_t v___x_2151_; 
v___x_2149_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2146_);
v___x_2150_ = lean_unsigned_to_nat(4u);
v___x_2151_ = lean_nat_dec_lt(v___x_2149_, v___x_2150_);
lean_dec(v___x_2149_);
if (v___x_2151_ == 0)
{
lean_object* v_ks_2152_; lean_object* v_vs_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v_ks_2152_ = lean_ctor_get(v_newNode_2146_, 0);
lean_inc_ref(v_ks_2152_);
v_vs_2153_ = lean_ctor_get(v_newNode_2146_, 1);
lean_inc_ref(v_vs_2153_);
lean_dec_ref(v_newNode_2146_);
v___x_2154_ = lean_unsigned_to_nat(0u);
v___x_2155_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___closed__0);
v___x_2156_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg(v_x_2089_, v_ks_2152_, v_vs_2153_, v___x_2154_, v___x_2155_);
lean_dec_ref(v_vs_2153_);
lean_dec_ref(v_ks_2152_);
return v___x_2156_;
}
else
{
return v_newNode_2146_;
}
}
else
{
return v_newNode_2146_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg(size_t v_depth_2159_, lean_object* v_keys_2160_, lean_object* v_vals_2161_, lean_object* v_i_2162_, lean_object* v_entries_2163_){
_start:
{
lean_object* v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = lean_array_get_size(v_keys_2160_);
v___x_2165_ = lean_nat_dec_lt(v_i_2162_, v___x_2164_);
if (v___x_2165_ == 0)
{
lean_dec(v_i_2162_);
return v_entries_2163_;
}
else
{
lean_object* v_k_2166_; lean_object* v_v_2167_; uint64_t v___x_2168_; size_t v_h_2169_; size_t v___x_2170_; lean_object* v___x_2171_; size_t v___x_2172_; size_t v___x_2173_; size_t v___x_2174_; size_t v_h_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; 
v_k_2166_ = lean_array_fget_borrowed(v_keys_2160_, v_i_2162_);
v_v_2167_ = lean_array_fget_borrowed(v_vals_2161_, v_i_2162_);
v___x_2168_ = l_Lean_instHashableMVarId_hash(v_k_2166_);
v_h_2169_ = lean_uint64_to_usize(v___x_2168_);
v___x_2170_ = ((size_t)5ULL);
v___x_2171_ = lean_unsigned_to_nat(1u);
v___x_2172_ = ((size_t)1ULL);
v___x_2173_ = lean_usize_sub(v_depth_2159_, v___x_2172_);
v___x_2174_ = lean_usize_mul(v___x_2170_, v___x_2173_);
v_h_2175_ = lean_usize_shift_right(v_h_2169_, v___x_2174_);
v___x_2176_ = lean_nat_add(v_i_2162_, v___x_2171_);
lean_dec(v_i_2162_);
lean_inc(v_v_2167_);
lean_inc(v_k_2166_);
v___x_2177_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(v_entries_2163_, v_h_2175_, v_depth_2159_, v_k_2166_, v_v_2167_);
v_i_2162_ = v___x_2176_;
v_entries_2163_ = v___x_2177_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg___boxed(lean_object* v_depth_2179_, lean_object* v_keys_2180_, lean_object* v_vals_2181_, lean_object* v_i_2182_, lean_object* v_entries_2183_){
_start:
{
size_t v_depth_boxed_2184_; lean_object* v_res_2185_; 
v_depth_boxed_2184_ = lean_unbox_usize(v_depth_2179_);
lean_dec(v_depth_2179_);
v_res_2185_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg(v_depth_boxed_2184_, v_keys_2180_, v_vals_2181_, v_i_2182_, v_entries_2183_);
lean_dec_ref(v_vals_2181_);
lean_dec_ref(v_keys_2180_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_x_2186_, lean_object* v_x_2187_, lean_object* v_x_2188_, lean_object* v_x_2189_, lean_object* v_x_2190_){
_start:
{
size_t v_x_15257__boxed_2191_; size_t v_x_15258__boxed_2192_; lean_object* v_res_2193_; 
v_x_15257__boxed_2191_ = lean_unbox_usize(v_x_2187_);
lean_dec(v_x_2187_);
v_x_15258__boxed_2192_ = lean_unbox_usize(v_x_2188_);
lean_dec(v_x_2188_);
v_res_2193_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(v_x_2186_, v_x_15257__boxed_2191_, v_x_15258__boxed_2192_, v_x_2189_, v_x_2190_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2___redArg(lean_object* v_x_2194_, lean_object* v_x_2195_, lean_object* v_x_2196_){
_start:
{
uint64_t v___x_2197_; size_t v___x_2198_; size_t v___x_2199_; lean_object* v___x_2200_; 
v___x_2197_ = l_Lean_instHashableMVarId_hash(v_x_2195_);
v___x_2198_ = lean_uint64_to_usize(v___x_2197_);
v___x_2199_ = ((size_t)1ULL);
v___x_2200_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(v_x_2194_, v___x_2198_, v___x_2199_, v_x_2195_, v_x_2196_);
return v___x_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(lean_object* v_mvarId_2201_, lean_object* v_val_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v___x_2205_; lean_object* v_mctx_2206_; lean_object* v_cache_2207_; lean_object* v_zetaDeltaFVarIds_2208_; lean_object* v_postponed_2209_; lean_object* v_diag_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2239_; 
v___x_2205_ = lean_st_ref_take(v___y_2203_);
v_mctx_2206_ = lean_ctor_get(v___x_2205_, 0);
v_cache_2207_ = lean_ctor_get(v___x_2205_, 1);
v_zetaDeltaFVarIds_2208_ = lean_ctor_get(v___x_2205_, 2);
v_postponed_2209_ = lean_ctor_get(v___x_2205_, 3);
v_diag_2210_ = lean_ctor_get(v___x_2205_, 4);
v_isSharedCheck_2239_ = !lean_is_exclusive(v___x_2205_);
if (v_isSharedCheck_2239_ == 0)
{
v___x_2212_ = v___x_2205_;
v_isShared_2213_ = v_isSharedCheck_2239_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_diag_2210_);
lean_inc(v_postponed_2209_);
lean_inc(v_zetaDeltaFVarIds_2208_);
lean_inc(v_cache_2207_);
lean_inc(v_mctx_2206_);
lean_dec(v___x_2205_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2239_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v_depth_2214_; lean_object* v_levelAssignDepth_2215_; lean_object* v_lmvarCounter_2216_; lean_object* v_mvarCounter_2217_; lean_object* v_lDecls_2218_; lean_object* v_decls_2219_; lean_object* v_userNames_2220_; lean_object* v_lAssignment_2221_; lean_object* v_eAssignment_2222_; lean_object* v_dAssignment_2223_; lean_object* v_instanceTypedMVars_2224_; lean_object* v___x_2226_; uint8_t v_isShared_2227_; uint8_t v_isSharedCheck_2238_; 
v_depth_2214_ = lean_ctor_get(v_mctx_2206_, 0);
v_levelAssignDepth_2215_ = lean_ctor_get(v_mctx_2206_, 1);
v_lmvarCounter_2216_ = lean_ctor_get(v_mctx_2206_, 2);
v_mvarCounter_2217_ = lean_ctor_get(v_mctx_2206_, 3);
v_lDecls_2218_ = lean_ctor_get(v_mctx_2206_, 4);
v_decls_2219_ = lean_ctor_get(v_mctx_2206_, 5);
v_userNames_2220_ = lean_ctor_get(v_mctx_2206_, 6);
v_lAssignment_2221_ = lean_ctor_get(v_mctx_2206_, 7);
v_eAssignment_2222_ = lean_ctor_get(v_mctx_2206_, 8);
v_dAssignment_2223_ = lean_ctor_get(v_mctx_2206_, 9);
v_instanceTypedMVars_2224_ = lean_ctor_get(v_mctx_2206_, 10);
v_isSharedCheck_2238_ = !lean_is_exclusive(v_mctx_2206_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2226_ = v_mctx_2206_;
v_isShared_2227_ = v_isSharedCheck_2238_;
goto v_resetjp_2225_;
}
else
{
lean_inc(v_instanceTypedMVars_2224_);
lean_inc(v_dAssignment_2223_);
lean_inc(v_eAssignment_2222_);
lean_inc(v_lAssignment_2221_);
lean_inc(v_userNames_2220_);
lean_inc(v_decls_2219_);
lean_inc(v_lDecls_2218_);
lean_inc(v_mvarCounter_2217_);
lean_inc(v_lmvarCounter_2216_);
lean_inc(v_levelAssignDepth_2215_);
lean_inc(v_depth_2214_);
lean_dec(v_mctx_2206_);
v___x_2226_ = lean_box(0);
v_isShared_2227_ = v_isSharedCheck_2238_;
goto v_resetjp_2225_;
}
v_resetjp_2225_:
{
lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2231_; 
v___x_2228_ = lean_box(0);
v___x_2229_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2___redArg(v_eAssignment_2222_, v_mvarId_2201_, v_val_2202_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 8, v___x_2229_);
v___x_2231_ = v___x_2226_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v_depth_2214_);
lean_ctor_set(v_reuseFailAlloc_2237_, 1, v_levelAssignDepth_2215_);
lean_ctor_set(v_reuseFailAlloc_2237_, 2, v_lmvarCounter_2216_);
lean_ctor_set(v_reuseFailAlloc_2237_, 3, v_mvarCounter_2217_);
lean_ctor_set(v_reuseFailAlloc_2237_, 4, v_lDecls_2218_);
lean_ctor_set(v_reuseFailAlloc_2237_, 5, v_decls_2219_);
lean_ctor_set(v_reuseFailAlloc_2237_, 6, v_userNames_2220_);
lean_ctor_set(v_reuseFailAlloc_2237_, 7, v_lAssignment_2221_);
lean_ctor_set(v_reuseFailAlloc_2237_, 8, v___x_2229_);
lean_ctor_set(v_reuseFailAlloc_2237_, 9, v_dAssignment_2223_);
lean_ctor_set(v_reuseFailAlloc_2237_, 10, v_instanceTypedMVars_2224_);
v___x_2231_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
lean_object* v___x_2233_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 0, v___x_2231_);
v___x_2233_ = v___x_2212_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2236_; 
v_reuseFailAlloc_2236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2236_, 0, v___x_2231_);
lean_ctor_set(v_reuseFailAlloc_2236_, 1, v_cache_2207_);
lean_ctor_set(v_reuseFailAlloc_2236_, 2, v_zetaDeltaFVarIds_2208_);
lean_ctor_set(v_reuseFailAlloc_2236_, 3, v_postponed_2209_);
lean_ctor_set(v_reuseFailAlloc_2236_, 4, v_diag_2210_);
v___x_2233_ = v_reuseFailAlloc_2236_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
lean_object* v___x_2234_; uint8_t v_tag_2235_; 
v___x_2234_ = lean_st_ref_put(v___y_2203_, v___x_2233_);
v_tag_2235_ = 0;
struct lean_results_1 _res = {v___x_2228_, v_tag_2235_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg___boxed(lean_object* v_mvarId_2240_, lean_object* v_val_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v_res_2244_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(v_mvarId_2240_, v_val_2241_, v___y_2242_);
v_res_2244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2244_, 0, _res.v0);
}
lean_dec(v___y_2242_);
return v_res_2244_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg(lean_object* v_keys_2245_, lean_object* v_k_2246_, uint8_t v_miss_2247_, size_t v_i_2248_){
_start:
{
size_t v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = lean_array_size(v_keys_2245_);
v___x_2250_ = lean_usize_dec_lt(v_i_2248_, v___x_2249_);
if (v___x_2250_ == 0)
{
return v_miss_2247_;
}
else
{
lean_object* v_key_2251_; uint8_t v___x_2252_; 
v_key_2251_ = lean_array_uget_borrowed(v_keys_2245_, v_i_2248_);
v___x_2252_ = l_Lean_instBEqMVarId_beq(v_k_2246_, v_key_2251_);
if (v___x_2252_ == 0)
{
size_t v___x_2253_; size_t v___x_2254_; 
v___x_2253_ = ((size_t)1ULL);
v___x_2254_ = lean_usize_add(v_i_2248_, v___x_2253_);
v_i_2248_ = v___x_2254_;
goto _start;
}
else
{
return v___x_2252_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg___boxed(lean_object* v_keys_2256_, lean_object* v_k_2257_, lean_object* v_miss_2258_, lean_object* v_i_2259_){
_start:
{
uint8_t v_miss_boxed_2260_; size_t v_i_boxed_2261_; uint8_t v_res_2262_; lean_object* v_r_2263_; 
v_miss_boxed_2260_ = lean_unbox(v_miss_2258_);
v_i_boxed_2261_ = lean_unbox_usize(v_i_2259_);
lean_dec(v_i_2259_);
v_res_2262_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg(v_keys_2256_, v_k_2257_, v_miss_boxed_2260_, v_i_boxed_2261_);
lean_dec(v_k_2257_);
lean_dec_ref(v_keys_2256_);
v_r_2263_ = lean_box(v_res_2262_);
return v_r_2263_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg(lean_object* v_x_2264_, size_t v_x_2265_, lean_object* v_x_2266_){
_start:
{
if (lean_ptr_tag(v_x_2264_) == 0)
{
lean_object* v_es_2267_; lean_object* v___x_2268_; size_t v___x_2269_; size_t v___x_2270_; lean_object* v_j_2271_; lean_object* v___x_2272_; 
v_es_2267_ = lean_ctor_get(v_x_2264_, 0);
v___x_2268_ = lean_box(2);
v___x_2269_ = ((size_t)31ULL);
v___x_2270_ = lean_usize_land(v_x_2265_, v___x_2269_);
v_j_2271_ = lean_usize_to_nat(v___x_2270_);
v___x_2272_ = lean_array_get_borrowed(v___x_2268_, v_es_2267_, v_j_2271_);
lean_dec(v_j_2271_);
switch(lean_obj_tag(v___x_2272_))
{
case 0:
{
lean_object* v_key_2273_; uint8_t v___x_2274_; 
v_key_2273_ = lean_ctor_get(v___x_2272_, 0);
v___x_2274_ = l_Lean_instBEqMVarId_beq(v_x_2266_, v_key_2273_);
return v___x_2274_;
}
case 1:
{
lean_object* v_node_2275_; size_t v___x_2276_; size_t v___x_2277_; 
v_node_2275_ = lean_ctor_get(v___x_2272_, 0);
v___x_2276_ = ((size_t)5ULL);
v___x_2277_ = lean_usize_shift_right(v_x_2265_, v___x_2276_);
v_x_2264_ = v_node_2275_;
v_x_2265_ = v___x_2277_;
goto _start;
}
case 2:
{
uint8_t v___x_2279_; 
v___x_2279_ = 0;
return v___x_2279_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2280_; uint8_t v___x_2281_; size_t v_i_2282_; uint8_t v___x_2283_; 
v_ks_2280_ = lean_ctor_get(v_x_2264_, 0);
v___x_2281_ = 0;
v_i_2282_ = ((size_t)0ULL);
v___x_2283_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg(v_ks_2280_, v_x_2266_, v___x_2281_, v_i_2282_);
return v___x_2283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_x_2284_, lean_object* v_x_2285_, lean_object* v_x_2286_){
_start:
{
size_t v_x_15482__boxed_2287_; uint8_t v_res_2288_; lean_object* v_r_2289_; 
v_x_15482__boxed_2287_ = lean_unbox_usize(v_x_2285_);
lean_dec(v_x_2285_);
v_res_2288_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg(v_x_2284_, v_x_15482__boxed_2287_, v_x_2286_);
lean_dec(v_x_2286_);
lean_dec_ref(v_x_2284_);
v_r_2289_ = lean_box(v_res_2288_);
return v_r_2289_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg(lean_object* v_x_2290_, lean_object* v_x_2291_){
_start:
{
uint64_t v___x_2292_; size_t v___x_2293_; uint8_t v___x_2294_; 
v___x_2292_ = l_Lean_instHashableMVarId_hash(v_x_2291_);
v___x_2293_ = lean_uint64_to_usize(v___x_2292_);
v___x_2294_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg(v_x_2290_, v___x_2293_, v_x_2291_);
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg___boxed(lean_object* v_x_2295_, lean_object* v_x_2296_){
_start:
{
uint8_t v_res_2297_; lean_object* v_r_2298_; 
v_res_2297_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg(v_x_2295_, v_x_2296_);
lean_dec(v_x_2296_);
lean_dec_ref(v_x_2295_);
v_r_2298_ = lean_box(v_res_2297_);
return v_r_2298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg(lean_object* v_mvarId_2299_, lean_object* v___y_2300_){
_start:
{
lean_object* v___x_2302_; lean_object* v_mctx_2303_; lean_object* v_eAssignment_2304_; uint8_t v___x_2305_; uint8_t v_tag_2306_; lean_object* v___x_2307_; 
v___x_2302_ = lean_st_ref_get(v___y_2300_);
v_mctx_2303_ = lean_ctor_get(v___x_2302_, 0);
lean_inc_ref(v_mctx_2303_);
lean_dec(v___x_2302_);
v_eAssignment_2304_ = lean_ctor_get(v_mctx_2303_, 8);
lean_inc_ref(v_eAssignment_2304_);
lean_dec_ref(v_mctx_2303_);
v___x_2305_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg(v_eAssignment_2304_, v_mvarId_2299_);
lean_dec_ref(v_eAssignment_2304_);
v_tag_2306_ = 0;
v___x_2307_ = lean_box(v___x_2305_);
struct lean_results_1 _res = {v___x_2307_, v_tag_2306_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg___boxed(lean_object* v_mvarId_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v_res_2311_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg(v_mvarId_2308_, v___y_2309_);
v_res_2311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2311_, 0, _res.v0);
}
lean_dec(v___y_2309_);
lean_dec(v_mvarId_2308_);
return v_res_2311_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__0));
v___x_2314_ = l_Lean_stringToMessageData(v___x_2313_);
return v___x_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1(lean_object* v___x_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_){
_start:
{
lean_object* v___y_2323_; uint8_t v___y_2324_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg(v___x_2315_, v___y_2319_);
v___y_2323_ = _res.v0;
v___y_2324_ = _res.v1;
}
if (v___y_2324_ == 0)
{
uint8_t v___x_2325_; 
v___x_2325_ = lean_unbox(v___y_2323_);
lean_dec(v___y_2323_);
if (v___x_2325_ == 0)
{
uint8_t v___x_2326_; lean_object* v___y_2327_; uint8_t v___y_2328_; 
v___x_2326_ = 1;
lean_inc(v___x_2315_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___x_2315_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2327_ = _res.v0;
v___y_2328_ = _res.v1;
}
if (v___y_2328_ == 0)
{
lean_object* v_toCold_2329_; lean_object* v_options_2330_; uint8_t v_hasTrace_2331_; 
v_toCold_2329_ = lean_ctor_get(v___y_2320_, 0);
v_options_2330_ = lean_ctor_get(v_toCold_2329_, 2);
v_hasTrace_2331_ = lean_ctor_get_uint8(v_options_2330_, sizeof(void*)*1);
if (v_hasTrace_2331_ == 0)
{
lean_object* v___y_2332_; uint8_t v___y_2333_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDefault(v___y_2327_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2332_ = _res.v0;
v___y_2333_ = _res.v1;
}
if (v___y_2333_ == 0)
{
lean_object* v___y_2334_; uint8_t v___y_2335_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(v___x_2315_, v___y_2332_, v___y_2319_);
v___y_2334_ = _res.v0;
v___y_2335_ = _res.v1;
}
if (v___y_2335_ == 0)
{
lean_object* v___x_2336_; uint8_t v_tag_2337_; 
lean_dec(v___y_2334_);
v___x_2336_ = lean_box(0);
v_tag_2337_ = 0;
struct lean_results_1 _res = {v___x_2336_, v_tag_2337_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2334_, v___y_2335_};
return _res;
}
}
else
{
uint8_t v_tag_2338_; 
lean_dec(v___x_2315_);
v_tag_2338_ = 1;
struct lean_results_1 _res = {v___y_2332_, v_tag_2338_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_2339_; lean_object* v___f_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; uint8_t v___x_2344_; lean_object* v___y_2346_; lean_object* v___y_2347_; lean_object* v_a_2348_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v_a_2364_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v_a_2369_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v_a_2374_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v_a_2387_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v_a_2392_; 
v_inheritedTraceOptions_2339_ = lean_ctor_get(v_toCold_2329_, 11);
lean_inc(v___y_2327_);
v___f_2340_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__0___boxed), 9, 1);
lean_closure_set(v___f_2340_, 0, v___y_2327_);
v___x_2341_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_2342_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0));
v___x_2343_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_2344_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2339_, v_options_2330_, v___x_2343_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2424_; uint8_t v___x_2425_; 
v___x_2424_ = l_Lean_trace_profiler;
v___x_2425_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_options_2330_, v___x_2424_);
if (v___x_2425_ == 0)
{
lean_object* v___y_2426_; uint8_t v___y_2427_; 
lean_dec_ref(v___f_2340_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDefault(v___y_2327_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2426_ = _res.v0;
v___y_2427_ = _res.v1;
}
if (v___y_2427_ == 0)
{
lean_object* v___y_2428_; uint8_t v___y_2429_; 
lean_inc(v___y_2426_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(v___x_2315_, v___y_2426_, v___y_2319_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
if (v___y_2429_ == 0)
{
lean_dec(v___y_2428_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2430_; uint8_t v_tag_2431_; 
lean_dec(v___y_2426_);
v___x_2430_ = lean_box(0);
v_tag_2431_ = 0;
struct lean_results_1 _res = {v___x_2430_, v_tag_2431_};
return _res;
}
else
{
lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2432_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1);
v___x_2433_ = lean_unsigned_to_nat(30u);
v___x_2434_ = l_Lean_inlineExprTrailing(v___y_2426_, v___x_2433_);
v___x_2435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2432_);
lean_ctor_set(v___x_2435_, 1, v___x_2434_);
return l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___x_2341_, v___x_2435_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
}
}
else
{
lean_dec(v___y_2426_);
struct lean_results_1 _res = {v___y_2428_, v___y_2429_};
return _res;
}
}
else
{
uint8_t v_tag_2438_; 
lean_dec(v___x_2315_);
v_tag_2438_ = 1;
struct lean_results_1 _res = {v___y_2426_, v_tag_2438_};
return _res;
}
}
else
{
goto v___jp_2394_;
}
}
else
{
goto v___jp_2394_;
}
v___jp_2345_:
{
lean_object* v___x_2349_; double v___x_2350_; double v___x_2351_; double v___x_2352_; double v___x_2353_; double v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; 
v___x_2349_ = lean_io_mono_nanos_now();
v___x_2350_ = lean_float_of_nat(v___y_2347_);
lean_dec(v___y_2347_);
v___x_2351_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2352_ = lean_float_div(v___x_2350_, v___x_2351_);
v___x_2353_ = lean_float_of_nat(v___x_2349_);
lean_dec(v___x_2349_);
v___x_2354_ = lean_float_div(v___x_2353_, v___x_2351_);
v___x_2355_ = lean_box_float(v___x_2352_);
v___x_2356_ = lean_box_float(v___x_2354_);
v___x_2357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2357_, 0, v___x_2355_);
lean_ctor_set(v___x_2357_, 1, v___x_2356_);
v___x_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2358_, 0, v_a_2348_);
lean_ctor_set(v___x_2358_, 1, v___x_2357_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3(v___x_2341_, v___x_2326_, v___x_2342_, v_options_2330_, v___x_2344_, v___y_2346_, v___f_2340_, v___x_2358_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
}
v___jp_2361_:
{
lean_object* v___x_2365_; 
v___x_2365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2365_, 0, v_a_2364_);
v___y_2346_ = v___y_2362_;
v___y_2347_ = v___y_2363_;
v_a_2348_ = v___x_2365_;
goto v___jp_2345_;
}
v___jp_2366_:
{
lean_object* v___x_2370_; 
v___x_2370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2370_, 0, v_a_2369_);
v___y_2346_ = v___y_2367_;
v___y_2347_ = v___y_2368_;
v_a_2348_ = v___x_2370_;
goto v___jp_2345_;
}
v___jp_2371_:
{
lean_object* v___x_2375_; double v___x_2376_; double v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2375_ = lean_io_get_num_heartbeats();
v___x_2376_ = lean_float_of_nat(v___y_2373_);
lean_dec(v___y_2373_);
v___x_2377_ = lean_float_of_nat(v___x_2375_);
lean_dec(v___x_2375_);
v___x_2378_ = lean_box_float(v___x_2376_);
v___x_2379_ = lean_box_float(v___x_2377_);
v___x_2380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2380_, 0, v___x_2378_);
lean_ctor_set(v___x_2380_, 1, v___x_2379_);
v___x_2381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2381_, 0, v_a_2374_);
lean_ctor_set(v___x_2381_, 1, v___x_2380_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3(v___x_2341_, v___x_2326_, v___x_2342_, v_options_2330_, v___x_2344_, v___y_2372_, v___f_2340_, v___x_2381_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
}
v___jp_2384_:
{
lean_object* v___x_2388_; 
v___x_2388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2388_, 0, v_a_2387_);
v___y_2372_ = v___y_2385_;
v___y_2373_ = v___y_2386_;
v_a_2374_ = v___x_2388_;
goto v___jp_2371_;
}
v___jp_2389_:
{
lean_object* v___x_2393_; 
v___x_2393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2393_, 0, v_a_2392_);
v___y_2372_ = v___y_2390_;
v___y_2373_ = v___y_2391_;
v_a_2374_ = v___x_2393_;
goto v___jp_2371_;
}
v___jp_2394_:
{
lean_object* v___y_2395_; uint8_t v___y_2396_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(v___y_2321_);
v___y_2395_ = _res.v0;
v___y_2396_ = _res.v1;
}
if (v___y_2396_ == 0)
{
lean_object* v___x_2397_; uint8_t v___x_2398_; 
v___x_2397_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2398_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_options_2330_, v___x_2397_);
if (v___x_2398_ == 0)
{
lean_object* v___x_2399_; lean_object* v___y_2400_; uint8_t v___y_2401_; 
v___x_2399_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_mkDefault(v___y_2327_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2400_ = _res.v0;
v___y_2401_ = _res.v1;
}
if (v___y_2401_ == 0)
{
lean_object* v___y_2402_; uint8_t v___y_2403_; 
lean_inc(v___y_2400_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(v___x_2315_, v___y_2400_, v___y_2319_);
v___y_2402_ = _res.v0;
v___y_2403_ = _res.v1;
}
if (v___y_2403_ == 0)
{
lean_dec(v___y_2402_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2404_; 
lean_dec(v___y_2400_);
v___x_2404_ = lean_box(0);
v___y_2367_ = v___y_2395_;
v___y_2368_ = v___x_2399_;
v_a_2369_ = v___x_2404_;
goto v___jp_2366_;
}
else
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___y_2409_; uint8_t v___y_2410_; 
v___x_2405_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1);
v___x_2406_ = lean_unsigned_to_nat(30u);
v___x_2407_ = l_Lean_inlineExprTrailing(v___y_2400_, v___x_2406_);
v___x_2408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2405_);
lean_ctor_set(v___x_2408_, 1, v___x_2407_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___x_2341_, v___x_2408_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
v___y_2367_ = v___y_2395_;
v___y_2368_ = v___x_2399_;
v_a_2369_ = v___y_2409_;
goto v___jp_2366_;
}
else
{
v___y_2362_ = v___y_2395_;
v___y_2363_ = v___x_2399_;
v_a_2364_ = v___y_2409_;
goto v___jp_2361_;
}
}
}
else
{
lean_dec(v___y_2400_);
v___y_2362_ = v___y_2395_;
v___y_2363_ = v___x_2399_;
v_a_2364_ = v___y_2402_;
goto v___jp_2361_;
}
}
else
{
lean_dec(v___x_2315_);
v___y_2362_ = v___y_2395_;
v___y_2363_ = v___x_2399_;
v_a_2364_ = v___y_2400_;
goto v___jp_2361_;
}
}
else
{
lean_object* v___x_2411_; lean_object* v___y_2412_; uint8_t v___y_2413_; 
v___x_2411_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_mkDefault(v___y_2327_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2412_ = _res.v0;
v___y_2413_ = _res.v1;
}
if (v___y_2413_ == 0)
{
lean_object* v___y_2414_; uint8_t v___y_2415_; 
lean_inc(v___y_2412_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(v___x_2315_, v___y_2412_, v___y_2319_);
v___y_2414_ = _res.v0;
v___y_2415_ = _res.v1;
}
if (v___y_2415_ == 0)
{
lean_dec(v___y_2414_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2416_; 
lean_dec(v___y_2412_);
v___x_2416_ = lean_box(0);
v___y_2390_ = v___y_2395_;
v___y_2391_ = v___x_2411_;
v_a_2392_ = v___x_2416_;
goto v___jp_2389_;
}
else
{
lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___y_2421_; uint8_t v___y_2422_; 
v___x_2417_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___closed__1);
v___x_2418_ = lean_unsigned_to_nat(30u);
v___x_2419_ = l_Lean_inlineExprTrailing(v___y_2412_, v___x_2418_);
v___x_2420_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2417_);
lean_ctor_set(v___x_2420_, 1, v___x_2419_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___x_2341_, v___x_2420_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2421_ = _res.v0;
v___y_2422_ = _res.v1;
}
if (v___y_2422_ == 0)
{
v___y_2390_ = v___y_2395_;
v___y_2391_ = v___x_2411_;
v_a_2392_ = v___y_2421_;
goto v___jp_2389_;
}
else
{
v___y_2385_ = v___y_2395_;
v___y_2386_ = v___x_2411_;
v_a_2387_ = v___y_2421_;
goto v___jp_2384_;
}
}
}
else
{
lean_dec(v___y_2412_);
v___y_2385_ = v___y_2395_;
v___y_2386_ = v___x_2411_;
v_a_2387_ = v___y_2414_;
goto v___jp_2384_;
}
}
else
{
lean_dec(v___x_2315_);
v___y_2385_ = v___y_2395_;
v___y_2386_ = v___x_2411_;
v_a_2387_ = v___y_2412_;
goto v___jp_2384_;
}
}
}
else
{
uint8_t v_tag_2423_; 
lean_dec_ref(v___f_2340_);
lean_dec(v___y_2327_);
lean_dec(v___x_2315_);
v_tag_2423_ = 1;
struct lean_results_1 _res = {v___y_2395_, v_tag_2423_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2439_; 
lean_dec(v___x_2315_);
v_tag_2439_ = 1;
struct lean_results_1 _res = {v___y_2327_, v_tag_2439_};
return _res;
}
}
else
{
lean_object* v___x_2440_; uint8_t v_tag_2441_; 
lean_dec(v___x_2315_);
v___x_2440_ = lean_box(0);
v_tag_2441_ = 0;
struct lean_results_1 _res = {v___x_2440_, v_tag_2441_};
return _res;
}
}
else
{
uint8_t v_tag_2442_; 
lean_dec(v___x_2315_);
v_tag_2442_ = 1;
struct lean_results_1 _res = {v___y_2323_, v_tag_2442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___boxed(lean_object* v___x_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_){
_start:
{
lean_object* v_res_2451_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1(v___x_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_);
v_res_2451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2451_, 0, _res.v0);
}
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
lean_dec(v___y_2447_);
lean_dec_ref(v___y_2446_);
lean_dec(v___y_2445_);
lean_dec_ref(v___y_2444_);
return v_res_2451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5(lean_object* v_as_2452_, size_t v_i_2453_, size_t v_stop_2454_, lean_object* v_b_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_){
_start:
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_usize_dec_eq(v_i_2453_, v_stop_2454_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; lean_object* v___f_2465_; lean_object* v___y_2466_; uint8_t v___y_2467_; 
v___x_2464_ = lean_array_uget_borrowed(v_as_2452_, v_i_2453_);
lean_inc_n(v___x_2464_, 2);
v___f_2465_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___lam__1___boxed), 8, 1);
lean_closure_set(v___f_2465_, 0, v___x_2464_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__4___redArg(v___x_2464_, v___f_2465_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
v___y_2466_ = _res.v0;
v___y_2467_ = _res.v1;
}
if (v___y_2467_ == 0)
{
size_t v___x_2468_; size_t v___x_2469_; 
v___x_2468_ = ((size_t)1ULL);
v___x_2469_ = lean_usize_add(v_i_2453_, v___x_2468_);
v_i_2453_ = v___x_2469_;
v_b_2455_ = v___y_2466_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2466_, v___y_2467_};
return _res;
}
}
else
{
uint8_t v_tag_2472_; 
v_tag_2472_ = 0;
struct lean_results_1 _res = {v_b_2455_, v_tag_2472_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5___boxed(lean_object* v_as_2473_, lean_object* v_i_2474_, lean_object* v_stop_2475_, lean_object* v_b_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_){
_start:
{
size_t v_i_boxed_2484_; size_t v_stop_boxed_2485_; lean_object* v_res_2486_; 
v_i_boxed_2484_ = lean_unbox_usize(v_i_2474_);
lean_dec(v_i_2474_);
v_stop_boxed_2485_ = lean_unbox_usize(v_stop_2475_);
lean_dec(v_stop_2475_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5(v_as_2473_, v_i_boxed_2484_, v_stop_boxed_2485_, v_b_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_);
v_res_2486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2486_, 0, _res.v0);
}
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec_ref(v___y_2477_);
lean_dec_ref(v_as_2473_);
return v_res_2486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault(lean_object* v_e_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_){
_start:
{
lean_object* v___y_2495_; uint8_t v___y_2496_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVarsNoDelayed(v_e_2487_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_);
v___y_2495_ = _res.v0;
v___y_2496_ = _res.v1;
}
if (v___y_2496_ == 0)
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; uint8_t v___x_2500_; 
v___x_2497_ = lean_unsigned_to_nat(0u);
v___x_2498_ = lean_array_get_size(v___y_2495_);
v___x_2499_ = lean_box(0);
v___x_2500_ = lean_nat_dec_lt(v___x_2497_, v___x_2498_);
if (v___x_2500_ == 0)
{
uint8_t v_tag_2501_; 
lean_dec(v___y_2495_);
v_tag_2501_ = 0;
struct lean_results_1 _res = {v___x_2499_, v_tag_2501_};
return _res;
}
else
{
size_t v___x_2502_; size_t v___x_2503_; lean_object* v___y_2504_; uint8_t v___y_2505_; 
v___x_2502_ = ((size_t)0ULL);
v___x_2503_ = lean_usize_of_nat(v___x_2498_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__5(v___y_2495_, v___x_2502_, v___x_2503_, v___x_2499_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_);
v___y_2504_ = _res.v0;
v___y_2505_ = _res.v1;
}
lean_dec(v___y_2495_);
struct lean_results_1 _res = {v___y_2504_, v___y_2505_};
return _res;
}
}
else
{
uint8_t v_tag_2506_; 
v_tag_2506_ = 1;
struct lean_results_1 _res = {v___y_2495_, v_tag_2506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault___boxed(lean_object* v_e_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_){
_start:
{
lean_object* v_res_2515_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault(v_e_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_, v_a_2513_);
v_res_2515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2515_, 0, _res.v0);
}
lean_dec(v_a_2513_);
lean_dec_ref(v_a_2512_);
lean_dec(v_a_2511_);
lean_dec_ref(v_a_2510_);
lean_dec(v_a_2509_);
lean_dec_ref(v_a_2508_);
return v_res_2515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0(lean_object* v_mvarId_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___redArg(v_mvarId_2516_, v___y_2520_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0___boxed(lean_object* v_mvarId_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_){
_start:
{
lean_object* v_res_2534_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0(v_mvarId_2526_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_, v___y_2532_);
v_res_2534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2534_, 0, _res.v0);
}
lean_dec(v___y_2532_);
lean_dec_ref(v___y_2531_);
lean_dec(v___y_2530_);
lean_dec_ref(v___y_2529_);
lean_dec(v___y_2528_);
lean_dec_ref(v___y_2527_);
lean_dec(v_mvarId_2526_);
return v_res_2534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1(lean_object* v_mvarId_2535_, lean_object* v_val_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___redArg(v_mvarId_2535_, v_val_2536_, v___y_2540_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1___boxed(lean_object* v_mvarId_2546_, lean_object* v_val_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_){
_start:
{
lean_object* v_res_2555_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1(v_mvarId_2546_, v_val_2547_, v___y_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_);
v_res_2555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2555_, 0, _res.v0);
}
lean_dec(v___y_2553_);
lean_dec_ref(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec_ref(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref(v___y_2548_);
return v_res_2555_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6(lean_object* v_00_u03b1_2556_, lean_object* v_x_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(v_x_2557_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___boxed(lean_object* v_00_u03b1_2567_, lean_object* v_x_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_){
_start:
{
lean_object* v_res_2576_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6(v_00_u03b1_2567_, v_x_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
lean_dec(v___y_2574_);
lean_dec_ref(v___y_2573_);
lean_dec(v___y_2572_);
lean_dec_ref(v___y_2571_);
lean_dec(v___y_2570_);
lean_dec_ref(v___y_2569_);
lean_dec_ref(v_x_2568_);
return v_res_2576_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0(lean_object* v_00_u03b2_2577_, lean_object* v_x_2578_, lean_object* v_x_2579_){
_start:
{
uint8_t v___x_2580_; 
v___x_2580_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___redArg(v_x_2578_, v_x_2579_);
return v___x_2580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2581_, lean_object* v_x_2582_, lean_object* v_x_2583_){
_start:
{
uint8_t v_res_2584_; lean_object* v_r_2585_; 
v_res_2584_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0(v_00_u03b2_2581_, v_x_2582_, v_x_2583_);
lean_dec(v_x_2583_);
lean_dec_ref(v_x_2582_);
v_r_2585_ = lean_box(v_res_2584_);
return v_r_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2(lean_object* v_00_u03b2_2586_, lean_object* v_x_2587_, lean_object* v_x_2588_, lean_object* v_x_2589_){
_start:
{
lean_object* v___x_2590_; 
v___x_2590_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2___redArg(v_x_2587_, v_x_2588_, v_x_2589_);
return v___x_2590_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5(lean_object* v_oldTraces_2591_, lean_object* v_data_2592_, lean_object* v_ref_2593_, lean_object* v_msg_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg(v_oldTraces_2591_, v_data_2592_, v_ref_2593_, v_msg_2594_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___boxed(lean_object* v_oldTraces_2604_, lean_object* v_data_2605_, lean_object* v_ref_2606_, lean_object* v_msg_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_){
_start:
{
lean_object* v_res_2615_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5(v_oldTraces_2604_, v_data_2605_, v_ref_2606_, v_msg_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_);
v_res_2615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2615_, 0, _res.v0);
}
lean_dec(v___y_2613_);
lean_dec_ref(v___y_2612_);
lean_dec(v___y_2611_);
lean_dec_ref(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2608_);
return v_res_2615_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_2616_, lean_object* v_x_2617_, size_t v_x_2618_, lean_object* v_x_2619_){
_start:
{
uint8_t v___x_2620_; 
v___x_2620_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___redArg(v_x_2617_, v_x_2618_, v_x_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_2621_, lean_object* v_x_2622_, lean_object* v_x_2623_, lean_object* v_x_2624_){
_start:
{
size_t v_x_16081__boxed_2625_; uint8_t v_res_2626_; lean_object* v_r_2627_; 
v_x_16081__boxed_2625_ = lean_unbox_usize(v_x_2623_);
lean_dec(v_x_2623_);
v_res_2626_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3(v_00_u03b2_2621_, v_x_2622_, v_x_16081__boxed_2625_, v_x_2624_);
lean_dec(v_x_2624_);
lean_dec_ref(v_x_2622_);
v_r_2627_ = lean_box(v_res_2626_);
return v_r_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_2628_, lean_object* v_x_2629_, size_t v_x_2630_, size_t v_x_2631_, lean_object* v_x_2632_, lean_object* v_x_2633_){
_start:
{
lean_object* v___x_2634_; 
v___x_2634_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___redArg(v_x_2629_, v_x_2630_, v_x_2631_, v_x_2632_, v_x_2633_);
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_2635_, lean_object* v_x_2636_, lean_object* v_x_2637_, lean_object* v_x_2638_, lean_object* v_x_2639_, lean_object* v_x_2640_){
_start:
{
size_t v_x_16092__boxed_2641_; size_t v_x_16093__boxed_2642_; lean_object* v_res_2643_; 
v_x_16092__boxed_2641_ = lean_unbox_usize(v_x_2637_);
lean_dec(v_x_2637_);
v_x_16093__boxed_2642_ = lean_unbox_usize(v_x_2638_);
lean_dec(v_x_2638_);
v_res_2643_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6(v_00_u03b2_2635_, v_x_2636_, v_x_16092__boxed_2641_, v_x_16093__boxed_2642_, v_x_2639_, v_x_2640_);
return v_res_2643_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10(lean_object* v_00_u03b2_2644_, lean_object* v_keys_2645_, lean_object* v_vals_2646_, lean_object* v_heq_2647_, lean_object* v_k_2648_, uint8_t v_miss_2649_, size_t v_i_2650_){
_start:
{
uint8_t v___x_2651_; 
v___x_2651_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___redArg(v_keys_2645_, v_k_2648_, v_miss_2649_, v_i_2650_);
return v___x_2651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10___boxed(lean_object* v_00_u03b2_2652_, lean_object* v_keys_2653_, lean_object* v_vals_2654_, lean_object* v_heq_2655_, lean_object* v_k_2656_, lean_object* v_miss_2657_, lean_object* v_i_2658_){
_start:
{
uint8_t v_miss_boxed_2659_; size_t v_i_boxed_2660_; uint8_t v_res_2661_; lean_object* v_r_2662_; 
v_miss_boxed_2659_ = lean_unbox(v_miss_2657_);
v_i_boxed_2660_ = lean_unbox_usize(v_i_2658_);
lean_dec(v_i_2658_);
v_res_2661_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__0_spec__0_spec__3_spec__10(v_00_u03b2_2652_, v_keys_2653_, v_vals_2654_, v_heq_2655_, v_k_2656_, v_miss_boxed_2659_, v_i_boxed_2660_);
lean_dec(v_k_2656_);
lean_dec_ref(v_vals_2654_);
lean_dec_ref(v_keys_2653_);
v_r_2662_ = lean_box(v_res_2661_);
return v_r_2662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13(lean_object* v_00_u03b2_2663_, lean_object* v_n_2664_, lean_object* v_k_2665_, lean_object* v_v_2666_){
_start:
{
lean_object* v___x_2667_; 
v___x_2667_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13___redArg(v_n_2664_, v_k_2665_, v_v_2666_);
return v___x_2667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14(lean_object* v_00_u03b2_2668_, size_t v_depth_2669_, lean_object* v_keys_2670_, lean_object* v_vals_2671_, lean_object* v_heq_2672_, lean_object* v_i_2673_, lean_object* v_entries_2674_){
_start:
{
lean_object* v___x_2675_; 
v___x_2675_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___redArg(v_depth_2669_, v_keys_2670_, v_vals_2671_, v_i_2673_, v_entries_2674_);
return v___x_2675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14___boxed(lean_object* v_00_u03b2_2676_, lean_object* v_depth_2677_, lean_object* v_keys_2678_, lean_object* v_vals_2679_, lean_object* v_heq_2680_, lean_object* v_i_2681_, lean_object* v_entries_2682_){
_start:
{
size_t v_depth_boxed_2683_; lean_object* v_res_2684_; 
v_depth_boxed_2683_ = lean_unbox_usize(v_depth_2677_);
lean_dec(v_depth_2677_);
v_res_2684_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__14(v_00_u03b2_2676_, v_depth_boxed_2683_, v_keys_2678_, v_vals_2679_, v_heq_2680_, v_i_2681_, v_entries_2682_);
lean_dec_ref(v_vals_2679_);
lean_dec_ref(v_keys_2678_);
return v_res_2684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13_spec__15(lean_object* v_00_u03b2_2685_, lean_object* v_x_2686_, lean_object* v_x_2687_, lean_object* v_x_2688_, lean_object* v_x_2689_){
_start:
{
lean_object* v___x_2690_; 
v___x_2690_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__1_spec__2_spec__6_spec__13_spec__15___redArg(v_x_2686_, v_x_2687_, v_x_2688_, v_x_2689_);
return v___x_2690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg(lean_object* v_e_2691_, lean_object* v___y_2692_){
_start:
{
uint8_t v___x_2694_; 
v___x_2694_ = l_Lean_Expr_hasMVar(v_e_2691_);
if (v___x_2694_ == 0)
{
uint8_t v_tag_2695_; 
v_tag_2695_ = 0;
struct lean_results_1 _res = {v_e_2691_, v_tag_2695_};
return _res;
}
else
{
lean_object* v___x_2696_; lean_object* v_mctx_2697_; lean_object* v___x_2698_; lean_object* v_fst_2699_; lean_object* v_snd_2700_; lean_object* v___x_2701_; lean_object* v_cache_2702_; lean_object* v_zetaDeltaFVarIds_2703_; lean_object* v_postponed_2704_; lean_object* v_diag_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2714_; 
v___x_2696_ = lean_st_ref_get(v___y_2692_);
v_mctx_2697_ = lean_ctor_get(v___x_2696_, 0);
lean_inc_ref(v_mctx_2697_);
lean_dec(v___x_2696_);
v___x_2698_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2691_, v_mctx_2697_);
v_fst_2699_ = lean_ctor_get(v___x_2698_, 0);
lean_inc(v_fst_2699_);
v_snd_2700_ = lean_ctor_get(v___x_2698_, 1);
lean_inc(v_snd_2700_);
lean_dec_ref(v___x_2698_);
v___x_2701_ = lean_st_ref_take(v___y_2692_);
v_cache_2702_ = lean_ctor_get(v___x_2701_, 1);
v_zetaDeltaFVarIds_2703_ = lean_ctor_get(v___x_2701_, 2);
v_postponed_2704_ = lean_ctor_get(v___x_2701_, 3);
v_diag_2705_ = lean_ctor_get(v___x_2701_, 4);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2701_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; 
v_unused_2715_ = lean_ctor_get(v___x_2701_, 0);
lean_dec(v_unused_2715_);
v___x_2707_ = v___x_2701_;
v_isShared_2708_ = v_isSharedCheck_2714_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_diag_2705_);
lean_inc(v_postponed_2704_);
lean_inc(v_zetaDeltaFVarIds_2703_);
lean_inc(v_cache_2702_);
lean_dec(v___x_2701_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2714_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v___x_2710_; 
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 0, v_snd_2700_);
v___x_2710_ = v___x_2707_;
goto v_reusejp_2709_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_snd_2700_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_cache_2702_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v_zetaDeltaFVarIds_2703_);
lean_ctor_set(v_reuseFailAlloc_2713_, 3, v_postponed_2704_);
lean_ctor_set(v_reuseFailAlloc_2713_, 4, v_diag_2705_);
v___x_2710_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2709_;
}
v_reusejp_2709_:
{
lean_object* v___x_2711_; uint8_t v_tag_2712_; 
v___x_2711_ = lean_st_ref_put(v___y_2692_, v___x_2710_);
v_tag_2712_ = 0;
struct lean_results_1 _res = {v_fst_2699_, v_tag_2712_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg___boxed(lean_object* v_e_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_){
_start:
{
lean_object* v_res_2719_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg(v_e_2716_, v___y_2717_);
v_res_2719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2719_, 0, _res.v0);
}
lean_dec(v___y_2717_);
return v_res_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1(lean_object* v_e_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg(v_e_2720_, v___y_2724_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___boxed(lean_object* v_e_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_){
_start:
{
lean_object* v_res_2738_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1(v_e_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v_res_2738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2738_, 0, _res.v0);
}
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
lean_dec(v___y_2734_);
lean_dec_ref(v___y_2733_);
lean_dec(v___y_2732_);
lean_dec_ref(v___y_2731_);
return v_res_2738_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2739_; 
v___x_2739_ = l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
return v___x_2739_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2(lean_object* v_msg_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_){
_start:
{
lean_object* v___x_2748_; lean_object* v___x_19413__overap_2749_; lean_object* v___x_2750_; 
v___x_2748_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___closed__0, &l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___closed__0);
v___x_19413__overap_2749_ = lean_panic_fn_borrowed(v___x_2748_, v_msg_2740_);
lean_inc(v___y_2746_);
lean_inc_ref(v___y_2745_);
lean_inc(v___y_2744_);
lean_inc_ref(v___y_2743_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2741_);
v___x_2750_ = lean_apply_7(v___x_19413__overap_2749_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2750_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2750_);
lean_dec_ref(v___x_2750_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2___boxed(lean_object* v_msg_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_){
_start:
{
lean_object* v_res_2759_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2(v_msg_2751_, v___y_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
v_res_2759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2759_, 0, _res.v0);
}
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2756_);
lean_dec(v___y_2755_);
lean_dec_ref(v___y_2754_);
lean_dec(v___y_2753_);
lean_dec_ref(v___y_2752_);
return v_res_2759_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___redArg(lean_object* v_a_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v_a_2760_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_, v___y_2765_, v___y_2766_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___redArg___boxed(lean_object* v_a_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v_res_2778_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___redArg(v_a_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_);
v_res_2778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2778_, 0, _res.v0);
}
lean_dec(v___y_2776_);
lean_dec_ref(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec_ref(v___y_2773_);
lean_dec(v___y_2772_);
lean_dec_ref(v___y_2771_);
return v_res_2778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7(lean_object* v_00_u03b1_2779_, lean_object* v_a_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v_a_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7___boxed(lean_object* v_00_u03b1_2790_, lean_object* v_a_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v_res_2799_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__7(v_00_u03b1_2790_, v_a_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2792_);
return v_res_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___lam__0(lean_object* v_k_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v_b_2803_, lean_object* v_c_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
lean_object* v___x_2810_; 
lean_inc(v___y_2808_);
lean_inc_ref(v___y_2807_);
lean_inc(v___y_2806_);
lean_inc_ref(v___y_2805_);
lean_inc(v___y_2802_);
lean_inc_ref(v___y_2801_);
v___x_2810_ = lean_apply_9(v_k_2800_, v_b_2803_, v_c_2804_, v___y_2801_, v___y_2802_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2810_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2810_);
lean_dec_ref(v___x_2810_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___lam__0___boxed(lean_object* v_k_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v_b_2814_, lean_object* v_c_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_){
_start:
{
lean_object* v_res_2821_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___lam__0(v_k_2811_, v___y_2812_, v___y_2813_, v_b_2814_, v_c_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_);
v_res_2821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2821_, 0, _res.v0);
}
lean_dec(v___y_2819_);
lean_dec_ref(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
lean_dec(v___y_2813_);
lean_dec_ref(v___y_2812_);
return v_res_2821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg(lean_object* v_type_2822_, lean_object* v_k_2823_, uint8_t v_cleanupAnnotations_2824_, uint8_t v_whnfType_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_){
_start:
{
lean_object* v___f_2833_; lean_object* v___y_2834_; uint8_t v___y_2835_; 
lean_inc(v___y_2827_);
lean_inc_ref(v___y_2826_);
v___f_2833_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2833_, 0, v_k_2823_);
lean_closure_set(v___f_2833_, 1, v___y_2826_);
lean_closure_set(v___f_2833_, 2, v___y_2827_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_2822_, v___f_2833_, v_cleanupAnnotations_2824_, v_whnfType_2825_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_);
v___y_2834_ = _res.v0;
v___y_2835_ = _res.v1;
}
if (v___y_2835_ == 0)
{
struct lean_results_1 _res = {v___y_2834_, v___y_2835_};
return _res;
}
else
{
uint8_t v_tag_2836_; 
v_tag_2836_ = 1;
struct lean_results_1 _res = {v___y_2834_, v_tag_2836_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg___boxed(lean_object* v_type_2837_, lean_object* v_k_2838_, lean_object* v_cleanupAnnotations_2839_, lean_object* v_whnfType_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2848_; uint8_t v_whnfType_boxed_2849_; lean_object* v_res_2850_; 
v_cleanupAnnotations_boxed_2848_ = lean_unbox(v_cleanupAnnotations_2839_);
v_whnfType_boxed_2849_ = lean_unbox(v_whnfType_2840_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg(v_type_2837_, v_k_2838_, v_cleanupAnnotations_boxed_2848_, v_whnfType_boxed_2849_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_);
v_res_2850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2850_, 0, _res.v0);
}
lean_dec(v___y_2846_);
lean_dec_ref(v___y_2845_);
lean_dec(v___y_2844_);
lean_dec_ref(v___y_2843_);
lean_dec(v___y_2842_);
lean_dec_ref(v___y_2841_);
return v_res_2850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9(lean_object* v_00_u03b1_2851_, lean_object* v_type_2852_, lean_object* v_k_2853_, uint8_t v_cleanupAnnotations_2854_, uint8_t v_whnfType_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg(v_type_2852_, v_k_2853_, v_cleanupAnnotations_2854_, v_whnfType_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___boxed(lean_object* v_00_u03b1_2865_, lean_object* v_type_2866_, lean_object* v_k_2867_, lean_object* v_cleanupAnnotations_2868_, lean_object* v_whnfType_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2877_; uint8_t v_whnfType_boxed_2878_; lean_object* v_res_2879_; 
v_cleanupAnnotations_boxed_2877_ = lean_unbox(v_cleanupAnnotations_2868_);
v_whnfType_boxed_2878_ = lean_unbox(v_whnfType_2869_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9(v_00_u03b1_2865_, v_type_2866_, v_k_2867_, v_cleanupAnnotations_boxed_2877_, v_whnfType_boxed_2878_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_);
v_res_2879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2879_, 0, _res.v0);
}
lean_dec(v___y_2875_);
lean_dec_ref(v___y_2874_);
lean_dec(v___y_2873_);
lean_dec_ref(v___y_2872_);
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
return v_res_2879_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; 
v___x_2881_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__0));
v___x_2882_ = l_Lean_stringToMessageData(v___x_2881_);
return v___x_2882_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0(lean_object* v_x_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
lean_object* v___x_2891_; uint8_t v_tag_2892_; 
v___x_2891_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__1, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__1_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___closed__1);
v_tag_2892_ = 0;
struct lean_results_1 _res = {v___x_2891_, v_tag_2892_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0___boxed(lean_object* v_x_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v_res_2901_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__0(v_x_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v_res_2901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2901_, 0, _res.v0);
}
lean_dec(v___y_2899_);
lean_dec_ref(v___y_2898_);
lean_dec(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
lean_dec_ref(v_x_2893_);
return v_res_2901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(lean_object* v___x_2902_, lean_object* v_fst_2903_, lean_object* v_____r_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_){
_start:
{
lean_object* v___x_2912_; uint8_t v_tag_2913_; 
v___x_2912_ = l_Lean_mkAppN(v___x_2902_, v_fst_2903_);
v_tag_2913_ = 0;
struct lean_results_1 _res = {v___x_2912_, v_tag_2913_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1___boxed(lean_object* v___x_2914_, lean_object* v_fst_2915_, lean_object* v_____r_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_){
_start:
{
lean_object* v_res_2924_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(v___x_2914_, v_fst_2915_, v_____r_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_);
v_res_2924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2924_, 0, _res.v0);
}
lean_dec(v___y_2922_);
lean_dec_ref(v___y_2921_);
lean_dec(v___y_2920_);
lean_dec_ref(v___y_2919_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
lean_dec_ref(v_fst_2915_);
return v_res_2924_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2926_; lean_object* v___x_2927_; 
v___x_2926_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__0));
v___x_2927_ = l_Lean_stringToMessageData(v___x_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2(lean_object* v_ctorName_2928_, uint8_t v___x_2929_, lean_object* v_x_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; uint8_t v_tag_2943_; 
v___x_2938_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__1, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__1_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___closed__1);
v___x_2939_ = l_Lean_MessageData_ofConstName(v_ctorName_2928_, v___x_2929_);
v___x_2940_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2938_);
lean_ctor_set(v___x_2940_, 1, v___x_2939_);
v___x_2941_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1);
v___x_2942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2940_);
lean_ctor_set(v___x_2942_, 1, v___x_2941_);
v_tag_2943_ = 0;
struct lean_results_1 _res = {v___x_2942_, v_tag_2943_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___boxed(lean_object* v_ctorName_2944_, lean_object* v___x_2945_, lean_object* v_x_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_){
_start:
{
uint8_t v___x_23619__boxed_2954_; lean_object* v_res_2955_; 
v___x_23619__boxed_2954_ = lean_unbox(v___x_2945_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2(v_ctorName_2944_, v___x_23619__boxed_2954_, v_x_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
v_res_2955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2955_, 0, _res.v0);
}
lean_dec(v___y_2952_);
lean_dec_ref(v___y_2951_);
lean_dec(v___y_2950_);
lean_dec_ref(v___y_2949_);
lean_dec(v___y_2948_);
lean_dec_ref(v___y_2947_);
lean_dec_ref(v_x_2946_);
return v_res_2955_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg(lean_object* v_k_2956_, lean_object* v_t_2957_){
_start:
{
if (!lean_is_scalar(v_t_2957_))
{
lean_object* v_k_2958_; lean_object* v_l_2959_; lean_object* v_r_2960_; uint8_t v___x_2961_; 
v_k_2958_ = lean_ctor_get(v_t_2957_, 1);
v_l_2959_ = lean_ctor_get(v_t_2957_, 3);
v_r_2960_ = lean_ctor_get(v_t_2957_, 4);
v___x_2961_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2956_, v_k_2958_);
switch(v___x_2961_)
{
case 0:
{
v_t_2957_ = v_l_2959_;
goto _start;
}
case 1:
{
uint8_t v___x_2963_; 
v___x_2963_ = 1;
return v___x_2963_;
}
case 2:
{
v_t_2957_ = v_r_2960_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2965_; 
v___x_2965_ = 0;
return v___x_2965_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg___boxed(lean_object* v_k_2966_, lean_object* v_t_2967_){
_start:
{
uint8_t v_res_2968_; lean_object* v_r_2969_; 
v_res_2968_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg(v_k_2966_, v_t_2967_);
lean_dec(v_t_2967_);
lean_dec(v_k_2966_);
v_r_2969_ = lean_box(v_res_2968_);
return v_r_2969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__5(lean_object* v___x_2970_, lean_object* v_as_2971_, size_t v_i_2972_, size_t v_stop_2973_, lean_object* v_b_2974_){
_start:
{
lean_object* v___y_2976_; uint8_t v___x_2980_; 
v___x_2980_ = lean_usize_dec_eq(v_i_2972_, v_stop_2973_);
if (v___x_2980_ == 0)
{
lean_object* v_fvarSet_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; uint8_t v___x_2984_; 
v_fvarSet_2981_ = lean_ctor_get(v___x_2970_, 1);
v___x_2982_ = lean_array_uget_borrowed(v_as_2971_, v_i_2972_);
v___x_2983_ = l_Lean_Expr_fvarId_x21(v___x_2982_);
v___x_2984_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg(v___x_2983_, v_fvarSet_2981_);
lean_dec(v___x_2983_);
if (v___x_2984_ == 0)
{
v___y_2976_ = v_b_2974_;
goto v___jp_2975_;
}
else
{
lean_object* v___x_2985_; 
lean_inc(v___x_2982_);
v___x_2985_ = lean_array_push(v_b_2974_, v___x_2982_);
v___y_2976_ = v___x_2985_;
goto v___jp_2975_;
}
}
else
{
return v_b_2974_;
}
v___jp_2975_:
{
size_t v___x_2977_; size_t v___x_2978_; 
v___x_2977_ = ((size_t)1ULL);
v___x_2978_ = lean_usize_add(v_i_2972_, v___x_2977_);
v_i_2972_ = v___x_2978_;
v_b_2974_ = v___y_2976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__5___boxed(lean_object* v___x_2986_, lean_object* v_as_2987_, lean_object* v_i_2988_, lean_object* v_stop_2989_, lean_object* v_b_2990_){
_start:
{
size_t v_i_boxed_2991_; size_t v_stop_boxed_2992_; lean_object* v_res_2993_; 
v_i_boxed_2991_ = lean_unbox_usize(v_i_2988_);
lean_dec(v_i_2988_);
v_stop_boxed_2992_ = lean_unbox_usize(v_stop_2989_);
lean_dec(v_stop_2989_);
v_res_2993_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__5(v___x_2986_, v_as_2987_, v_i_boxed_2991_, v_stop_boxed_2992_, v_b_2990_);
lean_dec_ref(v_as_2987_);
lean_dec_ref(v___x_2986_);
return v_res_2993_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__3(lean_object* v_a_2994_, lean_object* v_a_2995_){
_start:
{
if (!lean_is_scalar(v_a_2994_))
{
lean_object* v_head_2997_; lean_object* v_tail_2998_; lean_object* v___x_3000_; uint8_t v_isShared_3001_; uint8_t v_isSharedCheck_3007_; 
v_head_2997_ = lean_ctor_get(v_a_2994_, 0);
v_tail_2998_ = lean_ctor_get(v_a_2994_, 1);
v_isSharedCheck_3007_ = !lean_is_exclusive(v_a_2994_);
if (v_isSharedCheck_3007_ == 0)
{
v___x_3000_ = v_a_2994_;
v_isShared_3001_ = v_isSharedCheck_3007_;
goto v_resetjp_2999_;
}
else
{
lean_inc(v_tail_2998_);
lean_inc(v_head_2997_);
lean_dec(v_a_2994_);
v___x_3000_ = lean_box(0);
v_isShared_3001_ = v_isSharedCheck_3007_;
goto v_resetjp_2999_;
}
v_resetjp_2999_:
{
lean_object* v___x_3002_; lean_object* v___x_3004_; 
v___x_3002_ = l_Lean_MessageData_ofExpr(v_head_2997_);
if (v_isShared_3001_ == 0)
{
lean_ctor_set(v___x_3000_, 1, v_a_2995_);
lean_ctor_set(v___x_3000_, 0, v___x_3002_);
v___x_3004_ = v___x_3000_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v___x_3002_);
lean_ctor_set(v_reuseFailAlloc_3006_, 1, v_a_2995_);
v___x_3004_ = v_reuseFailAlloc_3006_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
v_a_2994_ = v_tail_2998_;
v_a_2995_ = v___x_3004_;
goto _start;
}
}
}
else
{
lean_object* v___x_2996_; 
v___x_2996_ = l_List_reverse___redArg(v_a_2995_);
return v___x_2996_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6_spec__6(lean_object* v_e_3008_){
_start:
{
if (lean_ptr_tag(v_e_3008_) == 0)
{
uint8_t v___x_3009_; 
v___x_3009_ = 2;
return v___x_3009_;
}
else
{
lean_object* v_a_3010_; uint8_t v___x_3011_; 
v_a_3010_ = lean_ctor_get(v_e_3008_, 0);
v___x_3011_ = l_Lean_Expr_hasSyntheticSorry(v_a_3010_);
if (v___x_3011_ == 0)
{
uint8_t v___x_3012_; 
v___x_3012_ = 0;
return v___x_3012_;
}
else
{
uint8_t v___x_3013_; 
v___x_3013_ = 1;
return v___x_3013_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6_spec__6___boxed(lean_object* v_e_3014_){
_start:
{
uint8_t v_res_3015_; lean_object* v_r_3016_; 
v_res_3015_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6_spec__6(v_e_3014_);
lean_dec_ref(v_e_3014_);
v_r_3016_ = lean_box(v_res_3015_);
return v_r_3016_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(lean_object* v_cls_3017_, uint8_t v_collapsed_3018_, lean_object* v_tag_3019_, lean_object* v_opts_3020_, uint8_t v_clsEnabled_3021_, lean_object* v_oldTraces_3022_, lean_object* v_msg_3023_, lean_object* v_resStartStop_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_){
_start:
{
lean_object* v_fst_3032_; lean_object* v_snd_3033_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v_data_3037_; lean_object* v_fst_3043_; lean_object* v_snd_3044_; lean_object* v___x_3045_; uint8_t v___x_3046_; lean_object* v___y_3048_; lean_object* v_a_3049_; uint8_t v___y_3064_; double v___y_3097_; 
v_fst_3032_ = lean_ctor_get(v_resStartStop_3024_, 0);
lean_inc(v_fst_3032_);
v_snd_3033_ = lean_ctor_get(v_resStartStop_3024_, 1);
lean_inc(v_snd_3033_);
lean_dec_ref(v_resStartStop_3024_);
v_fst_3043_ = lean_ctor_get(v_snd_3033_, 0);
lean_inc(v_fst_3043_);
v_snd_3044_ = lean_ctor_get(v_snd_3033_, 1);
lean_inc(v_snd_3044_);
lean_dec(v_snd_3033_);
v___x_3045_ = l_Lean_trace_profiler;
v___x_3046_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_opts_3020_, v___x_3045_);
if (v___x_3046_ == 0)
{
v___y_3064_ = v___x_3046_;
goto v___jp_3063_;
}
else
{
lean_object* v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3103_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_opts_3020_, v___x_3102_);
if (v___x_3103_ == 0)
{
lean_object* v___x_3104_; lean_object* v___x_3105_; double v___x_3106_; double v___x_3107_; double v___x_3108_; 
v___x_3104_ = l_Lean_trace_profiler_threshold;
v___x_3105_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(v_opts_3020_, v___x_3104_);
v___x_3106_ = lean_float_of_nat(v___x_3105_);
lean_dec(v___x_3105_);
v___x_3107_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3108_ = lean_float_div(v___x_3106_, v___x_3107_);
v___y_3097_ = v___x_3108_;
goto v___jp_3096_;
}
else
{
lean_object* v___x_3109_; lean_object* v___x_3110_; double v___x_3111_; 
v___x_3109_ = l_Lean_trace_profiler_threshold;
v___x_3110_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__8(v_opts_3020_, v___x_3109_);
v___x_3111_ = lean_float_of_nat(v___x_3110_);
lean_dec(v___x_3110_);
v___y_3097_ = v___x_3111_;
goto v___jp_3096_;
}
}
v___jp_3034_:
{
lean_object* v___y_3038_; uint8_t v___y_3039_; 
lean_inc(v___y_3036_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__5___redArg(v_oldTraces_3022_, v_data_3037_, v___y_3036_, v___y_3035_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_);
v___y_3038_ = _res.v0;
v___y_3039_ = _res.v1;
}
if (v___y_3039_ == 0)
{
lean_object* v___y_3040_; uint8_t v___y_3041_; 
lean_dec(v___y_3038_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(v_fst_3032_);
v___y_3040_ = _res.v0;
v___y_3041_ = _res.v1;
}
lean_dec(v_fst_3032_);
struct lean_results_1 _res = {v___y_3040_, v___y_3041_};
return _res;
}
else
{
uint8_t v_tag_3042_; 
lean_dec(v_fst_3032_);
v_tag_3042_ = 1;
struct lean_results_1 _res = {v___y_3038_, v_tag_3042_};
return _res;
}
}
v___jp_3047_:
{
uint8_t v_result_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; double v___x_3053_; lean_object* v_data_3054_; 
v_result_3050_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6_spec__6(v_fst_3032_);
v___x_3051_ = lean_box(v_result_3050_);
v___x_3052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3052_, 0, v___x_3051_);
v___x_3053_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_3019_);
lean_inc_ref(v___x_3052_);
lean_inc(v_cls_3017_);
v_data_3054_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3054_, 0, v_cls_3017_);
lean_ctor_set(v_data_3054_, 1, v___x_3052_);
lean_ctor_set(v_data_3054_, 2, v_tag_3019_);
lean_ctor_set_float(v_data_3054_, sizeof(void*)*3, v___x_3053_);
lean_ctor_set_float(v_data_3054_, sizeof(void*)*3 + 8, v___x_3053_);
lean_ctor_set_uint8(v_data_3054_, sizeof(void*)*3 + 16, v_collapsed_3018_);
if (v___x_3046_ == 0)
{
lean_dec_ref_known(v___x_3052_, 1);
lean_dec(v_snd_3044_);
lean_dec(v_fst_3043_);
lean_dec_ref(v_tag_3019_);
lean_dec(v_cls_3017_);
v___y_3035_ = v_a_3049_;
v___y_3036_ = v___y_3048_;
v_data_3037_ = v_data_3054_;
goto v___jp_3034_;
}
else
{
lean_object* v_data_3055_; double v___x_3056_; double v___x_3057_; 
lean_dec_ref_known(v_data_3054_, 3);
v_data_3055_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3055_, 0, v_cls_3017_);
lean_ctor_set(v_data_3055_, 1, v___x_3052_);
lean_ctor_set(v_data_3055_, 2, v_tag_3019_);
v___x_3056_ = lean_unbox_float(v_fst_3043_);
lean_dec(v_fst_3043_);
lean_ctor_set_float(v_data_3055_, sizeof(void*)*3, v___x_3056_);
v___x_3057_ = lean_unbox_float(v_snd_3044_);
lean_dec(v_snd_3044_);
lean_ctor_set_float(v_data_3055_, sizeof(void*)*3 + 8, v___x_3057_);
lean_ctor_set_uint8(v_data_3055_, sizeof(void*)*3 + 16, v_collapsed_3018_);
v___y_3035_ = v_a_3049_;
v___y_3036_ = v___y_3048_;
v_data_3037_ = v_data_3055_;
goto v___jp_3034_;
}
}
v___jp_3058_:
{
lean_object* v_ref_3059_; lean_object* v___x_3060_; 
v_ref_3059_ = lean_ctor_get(v___y_3029_, 2);
lean_inc(v___y_3030_);
lean_inc_ref(v___y_3029_);
lean_inc(v___y_3028_);
lean_inc_ref(v___y_3027_);
lean_inc(v___y_3026_);
lean_inc_ref(v___y_3025_);
lean_inc(v_fst_3032_);
v___x_3060_ = lean_apply_8(v_msg_3023_, v_fst_3032_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_, lean_box(0));
if (lean_ptr_tag(v___x_3060_) == 0)
{
lean_object* v_a_3061_; 
v_a_3061_ = lean_ctor_get(v___x_3060_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___x_3060_, 1);
v___y_3048_ = v_ref_3059_;
v_a_3049_ = v_a_3061_;
goto v___jp_3047_;
}
else
{
lean_object* v___x_3062_; 
lean_dec_ref_known(v___x_3060_, 1);
v___x_3062_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3___closed__1);
v___y_3048_ = v_ref_3059_;
v_a_3049_ = v___x_3062_;
goto v___jp_3047_;
}
}
v___jp_3063_:
{
if (v_clsEnabled_3021_ == 0)
{
if (v___y_3064_ == 0)
{
lean_object* v___x_3065_; lean_object* v_traceState_3066_; lean_object* v_env_3067_; lean_object* v_nextMacroScope_3068_; lean_object* v_ngen_3069_; lean_object* v_auxDeclNGen_3070_; lean_object* v_cache_3071_; lean_object* v_recordedDeps_3072_; lean_object* v_messages_3073_; lean_object* v_infoState_3074_; lean_object* v_snapshotTasks_3075_; lean_object* v___x_3077_; uint8_t v_isShared_3078_; uint8_t v_isSharedCheck_3095_; 
lean_dec(v_snd_3044_);
lean_dec(v_fst_3043_);
lean_dec_ref(v_msg_3023_);
lean_dec_ref(v_tag_3019_);
lean_dec(v_cls_3017_);
v___x_3065_ = lean_st_ref_take(v___y_3030_);
v_traceState_3066_ = lean_ctor_get(v___x_3065_, 4);
v_env_3067_ = lean_ctor_get(v___x_3065_, 0);
v_nextMacroScope_3068_ = lean_ctor_get(v___x_3065_, 1);
v_ngen_3069_ = lean_ctor_get(v___x_3065_, 2);
v_auxDeclNGen_3070_ = lean_ctor_get(v___x_3065_, 3);
v_cache_3071_ = lean_ctor_get(v___x_3065_, 5);
v_recordedDeps_3072_ = lean_ctor_get(v___x_3065_, 6);
v_messages_3073_ = lean_ctor_get(v___x_3065_, 7);
v_infoState_3074_ = lean_ctor_get(v___x_3065_, 8);
v_snapshotTasks_3075_ = lean_ctor_get(v___x_3065_, 9);
v_isSharedCheck_3095_ = !lean_is_exclusive(v___x_3065_);
if (v_isSharedCheck_3095_ == 0)
{
v___x_3077_ = v___x_3065_;
v_isShared_3078_ = v_isSharedCheck_3095_;
goto v_resetjp_3076_;
}
else
{
lean_inc(v_snapshotTasks_3075_);
lean_inc(v_infoState_3074_);
lean_inc(v_messages_3073_);
lean_inc(v_recordedDeps_3072_);
lean_inc(v_cache_3071_);
lean_inc(v_traceState_3066_);
lean_inc(v_auxDeclNGen_3070_);
lean_inc(v_ngen_3069_);
lean_inc(v_nextMacroScope_3068_);
lean_inc(v_env_3067_);
lean_dec(v___x_3065_);
v___x_3077_ = lean_box(0);
v_isShared_3078_ = v_isSharedCheck_3095_;
goto v_resetjp_3076_;
}
v_resetjp_3076_:
{
uint64_t v_tid_3079_; lean_object* v_traces_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3094_; 
v_tid_3079_ = lean_ctor_get_uint64(v_traceState_3066_, sizeof(void*)*1);
v_traces_3080_ = lean_ctor_get(v_traceState_3066_, 0);
v_isSharedCheck_3094_ = !lean_is_exclusive(v_traceState_3066_);
if (v_isSharedCheck_3094_ == 0)
{
v___x_3082_ = v_traceState_3066_;
v_isShared_3083_ = v_isSharedCheck_3094_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_traces_3080_);
lean_dec(v_traceState_3066_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3094_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___x_3084_; lean_object* v___x_3086_; 
v___x_3084_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3022_, v_traces_3080_);
lean_dec_ref(v_traces_3080_);
if (v_isShared_3083_ == 0)
{
lean_ctor_set(v___x_3082_, 0, v___x_3084_);
v___x_3086_ = v___x_3082_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v___x_3084_);
lean_ctor_set_uint64(v_reuseFailAlloc_3093_, sizeof(void*)*1, v_tid_3079_);
v___x_3086_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3088_; 
if (v_isShared_3078_ == 0)
{
lean_ctor_set(v___x_3077_, 4, v___x_3086_);
v___x_3088_ = v___x_3077_;
goto v_reusejp_3087_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_env_3067_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v_nextMacroScope_3068_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_ngen_3069_);
lean_ctor_set(v_reuseFailAlloc_3092_, 3, v_auxDeclNGen_3070_);
lean_ctor_set(v_reuseFailAlloc_3092_, 4, v___x_3086_);
lean_ctor_set(v_reuseFailAlloc_3092_, 5, v_cache_3071_);
lean_ctor_set(v_reuseFailAlloc_3092_, 6, v_recordedDeps_3072_);
lean_ctor_set(v_reuseFailAlloc_3092_, 7, v_messages_3073_);
lean_ctor_set(v_reuseFailAlloc_3092_, 8, v_infoState_3074_);
lean_ctor_set(v_reuseFailAlloc_3092_, 9, v_snapshotTasks_3075_);
v___x_3088_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3087_;
}
v_reusejp_3087_:
{
lean_object* v___x_3089_; lean_object* v___y_3090_; uint8_t v___y_3091_; 
v___x_3089_ = lean_st_ref_put(v___y_3030_, v___x_3088_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__3_spec__6___redArg(v_fst_3032_);
v___y_3090_ = _res.v0;
v___y_3091_ = _res.v1;
}
lean_dec(v_fst_3032_);
struct lean_results_1 _res = {v___y_3090_, v___y_3091_};
return _res;
}
}
}
}
}
else
{
goto v___jp_3058_;
}
}
else
{
goto v___jp_3058_;
}
}
v___jp_3096_:
{
double v___x_3098_; double v___x_3099_; double v___x_3100_; uint8_t v___x_3101_; 
v___x_3098_ = lean_unbox_float(v_snd_3044_);
v___x_3099_ = lean_unbox_float(v_fst_3043_);
v___x_3100_ = lean_float_sub(v___x_3098_, v___x_3099_);
v___x_3101_ = lean_float_decLt(v___y_3097_, v___x_3100_);
v___y_3064_ = v___x_3101_;
goto v___jp_3063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6___boxed(lean_object* v_cls_3112_, lean_object* v_collapsed_3113_, lean_object* v_tag_3114_, lean_object* v_opts_3115_, lean_object* v_clsEnabled_3116_, lean_object* v_oldTraces_3117_, lean_object* v_msg_3118_, lean_object* v_resStartStop_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
uint8_t v_collapsed_boxed_3127_; uint8_t v_clsEnabled_boxed_3128_; lean_object* v_res_3129_; 
v_collapsed_boxed_3127_ = lean_unbox(v_collapsed_3113_);
v_clsEnabled_boxed_3128_ = lean_unbox(v_clsEnabled_3116_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(v_cls_3112_, v_collapsed_boxed_3127_, v_tag_3114_, v_opts_3115_, v_clsEnabled_boxed_3128_, v_oldTraces_3117_, v_msg_3118_, v_resStartStop_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_);
v_res_3129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3129_, 0, _res.v0);
}
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec_ref(v_opts_3115_);
return v_res_3129_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__3(void){
_start:
{
lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3133_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__2));
v___x_3134_ = lean_unsigned_to_nat(6u);
v___x_3135_ = lean_unsigned_to_nat(108u);
v___x_3136_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__1));
v___x_3137_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__0));
v___x_3138_ = l_mkPanicMessageWithDecl(v___x_3137_, v___x_3136_, v___x_3135_, v___x_3134_, v___x_3133_);
return v___x_3138_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__5(void){
_start:
{
lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3140_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__4));
v___x_3141_ = l_Lean_stringToMessageData(v___x_3140_);
return v___x_3141_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__7(void){
_start:
{
lean_object* v___x_3143_; lean_object* v___x_3144_; 
v___x_3143_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__6));
v___x_3144_ = l_Lean_stringToMessageData(v___x_3143_);
return v___x_3144_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__9(void){
_start:
{
lean_object* v___x_3146_; lean_object* v___x_3147_; 
v___x_3146_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__8));
v___x_3147_ = l_Lean_stringToMessageData(v___x_3146_);
return v___x_3147_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__10(void){
_start:
{
lean_object* v___x_3148_; lean_object* v___x_3149_; 
v___x_3148_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0));
v___x_3149_ = l_Lean_stringToMessageData(v___x_3148_);
return v___x_3149_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__12(void){
_start:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; 
v___x_3151_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__11));
v___x_3152_ = l_Lean_stringToMessageData(v___x_3151_);
return v___x_3152_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14(void){
_start:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; 
v___x_3154_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__13));
v___x_3155_ = l_Lean_stringToMessageData(v___x_3154_);
return v___x_3155_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16(void){
_start:
{
lean_object* v___x_3157_; lean_object* v___x_3158_; 
v___x_3157_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__15));
v___x_3158_ = l_Lean_stringToMessageData(v___x_3157_);
return v___x_3158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6(lean_object* v_inductiveTypeName_3166_, lean_object* v_us_3167_, lean_object* v_xs_3168_, lean_object* v___x_3169_, lean_object* v_ctorName_3170_, lean_object* v___x_3171_, lean_object* v___f_3172_, lean_object* v_insts_3173_, lean_object* v_localInst2Index_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_){
_start:
{
lean_object* v___x_3182_; lean_object* v_type_3183_; uint8_t v___y_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; uint8_t v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3232_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3261_; lean_object* v___y_3262_; lean_object* v___y_3263_; lean_object* v___y_3264_; lean_object* v___y_3265_; lean_object* v___y_3266_; lean_object* v___y_3272_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v___y_3278_; lean_object* v_val_3289_; lean_object* v___y_3304_; lean_object* v___y_3309_; lean_object* v___x_3313_; lean_object* v_env_3314_; uint8_t v___x_3315_; uint8_t v___x_3316_; 
lean_inc(v_us_3167_);
lean_inc(v_inductiveTypeName_3166_);
v___x_3182_ = l_Lean_Expr_const___override(v_inductiveTypeName_3166_, v_us_3167_);
v_type_3183_ = l_Lean_mkAppN(v___x_3182_, v_xs_3168_);
v___x_3313_ = lean_st_ref_get(v___y_3180_);
v_env_3314_ = lean_ctor_get(v___x_3313_, 0);
lean_inc_ref(v_env_3314_);
lean_dec(v___x_3313_);
v___x_3315_ = l_Lean_isStructure(v_env_3314_, v_inductiveTypeName_3166_);
lean_dec_ref(v_env_3314_);
v___x_3316_ = 1;
if (v___x_3315_ == 0)
{
lean_object* v_toCold_3317_; lean_object* v_options_3318_; lean_object* v_inheritedTraceOptions_3319_; uint8_t v_hasTrace_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
lean_dec_ref(v___f_3172_);
v_toCold_3317_ = lean_ctor_get(v___y_3179_, 0);
v_options_3318_ = lean_ctor_get(v_toCold_3317_, 2);
v_inheritedTraceOptions_3319_ = lean_ctor_get(v_toCold_3317_, 11);
v_hasTrace_3320_ = lean_ctor_get_uint8(v_options_3318_, sizeof(void*)*1);
lean_inc(v_ctorName_3170_);
v___x_3321_ = l_Lean_Expr_const___override(v_ctorName_3170_, v_us_3167_);
v___x_3322_ = l_Lean_mkAppN(v___x_3321_, v___x_3171_);
if (v_hasTrace_3320_ == 0)
{
lean_object* v___x_3323_; 
lean_dec(v_ctorName_3170_);
lean_inc_ref(v___x_3322_);
v___x_3323_ = lean_infer_type(v___x_3322_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
if (lean_ptr_tag(v___x_3323_) == 0)
{
lean_object* v_a_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; lean_object* v___y_3327_; uint8_t v___y_3328_; 
v_a_3324_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_a_3324_);
lean_dec_ref_known(v___x_3323_, 1);
v___x_3325_ = lean_box(0);
v___x_3326_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_3324_, v___x_3325_, v___x_3326_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3327_ = _res.v0;
v___y_3328_ = _res.v1;
}
if (v___y_3328_ == 0)
{
lean_object* v_snd_3329_; lean_object* v_fst_3330_; lean_object* v___x_3332_; uint8_t v_isShared_3333_; uint8_t v_isSharedCheck_3360_; 
v_snd_3329_ = lean_ctor_get(v___y_3327_, 1);
v_fst_3330_ = lean_ctor_get(v___y_3327_, 0);
v_isSharedCheck_3360_ = !lean_is_exclusive(v___y_3327_);
if (v_isSharedCheck_3360_ == 0)
{
v___x_3332_ = v___y_3327_;
v_isShared_3333_ = v_isSharedCheck_3360_;
goto v_resetjp_3331_;
}
else
{
lean_inc(v_snd_3329_);
lean_inc(v_fst_3330_);
lean_dec(v___y_3327_);
v___x_3332_ = lean_box(0);
v_isShared_3333_ = v_isSharedCheck_3360_;
goto v_resetjp_3331_;
}
v_resetjp_3331_:
{
lean_object* v_snd_3334_; lean_object* v___x_3336_; uint8_t v_isShared_3337_; uint8_t v_isSharedCheck_3358_; 
v_snd_3334_ = lean_ctor_get(v_snd_3329_, 1);
v_isSharedCheck_3358_ = !lean_is_exclusive(v_snd_3329_);
if (v_isSharedCheck_3358_ == 0)
{
lean_object* v_unused_3359_; 
v_unused_3359_ = lean_ctor_get(v_snd_3329_, 0);
lean_dec(v_unused_3359_);
v___x_3336_ = v_snd_3329_;
v_isShared_3337_ = v_isSharedCheck_3358_;
goto v_resetjp_3335_;
}
else
{
lean_inc(v_snd_3334_);
lean_dec(v_snd_3329_);
v___x_3336_ = lean_box(0);
v_isShared_3337_ = v_isSharedCheck_3358_;
goto v_resetjp_3335_;
}
v_resetjp_3335_:
{
lean_object* v___y_3338_; uint8_t v___y_3339_; 
lean_inc(v_snd_3334_);
lean_inc_ref(v_type_3183_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_3183_, v_snd_3334_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3338_ = _res.v0;
v___y_3339_ = _res.v1;
}
if (v___y_3339_ == 0)
{
uint8_t v___x_3340_; 
v___x_3340_ = lean_unbox(v___y_3338_);
lean_dec(v___y_3338_);
if (v___x_3340_ == 0)
{
lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3344_; 
lean_dec(v_fst_3330_);
lean_dec_ref(v___x_3322_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v___x_3341_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14);
v___x_3342_ = l_Lean_indentExpr(v_type_3183_);
if (v_isShared_3337_ == 0)
{
lean_ctor_set_tag(v___x_3336_, 8);
lean_ctor_set(v___x_3336_, 1, v___x_3342_);
lean_ctor_set(v___x_3336_, 0, v___x_3341_);
v___x_3344_ = v___x_3336_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v___x_3341_);
lean_ctor_set(v_reuseFailAlloc_3354_, 1, v___x_3342_);
v___x_3344_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
lean_object* v___x_3345_; lean_object* v___x_3347_; 
v___x_3345_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16);
if (v_isShared_3333_ == 0)
{
lean_ctor_set_tag(v___x_3332_, 8);
lean_ctor_set(v___x_3332_, 1, v___x_3345_);
lean_ctor_set(v___x_3332_, 0, v___x_3344_);
v___x_3347_ = v___x_3332_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3353_, 1, v___x_3345_);
v___x_3347_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___y_3350_; uint8_t v___y_3351_; uint8_t v_tag_3352_; 
v___x_3348_ = l_Lean_indentExpr(v_snd_3334_);
v___x_3349_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3347_);
lean_ctor_set(v___x_3349_, 1, v___x_3348_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v___x_3349_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3350_ = _res.v0;
v___y_3351_ = _res.v1;
}
v_tag_3352_ = 1;
struct lean_results_1 _res = {v___y_3350_, v_tag_3352_};
return _res;
}
}
}
else
{
lean_object* v___x_3355_; lean_object* v___x_3356_; 
lean_del_object(v___x_3336_);
lean_dec(v_snd_3334_);
lean_del_object(v___x_3332_);
v___x_3355_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(v___x_3322_, v_fst_3330_, v___x_3355_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3356_, 0, _res.v0);
}
lean_dec(v_fst_3330_);
v___y_3309_ = v___x_3356_;
goto v___jp_3308_;
}
}
else
{
uint8_t v_tag_3357_; 
lean_del_object(v___x_3336_);
lean_dec(v_snd_3334_);
lean_del_object(v___x_3332_);
lean_dec(v_fst_3330_);
lean_dec_ref(v___x_3322_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_tag_3357_ = 1;
struct lean_results_1 _res = {v___y_3338_, v_tag_3357_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3361_; 
lean_dec_ref(v___x_3322_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_tag_3361_ = 1;
struct lean_results_1 _res = {v___y_3327_, v_tag_3361_};
return _res;
}
}
else
{
lean_object* v_a_3362_; uint8_t v_tag_3363_; 
lean_dec_ref(v___x_3322_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_a_3362_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_a_3362_);
lean_dec_ref_known(v___x_3323_, 1);
v_tag_3363_ = 1;
struct lean_results_1 _res = {v_a_3362_, v_tag_3363_};
return _res;
}
}
else
{
lean_object* v___x_3364_; lean_object* v___f_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; uint8_t v___x_3369_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v_a_3373_; lean_object* v___y_3386_; lean_object* v___y_3387_; lean_object* v_a_3388_; lean_object* v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3393_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v_a_3405_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v_a_3417_; lean_object* v___y_3420_; lean_object* v___y_3421_; lean_object* v___y_3422_; 
v___x_3364_ = lean_box(v___x_3315_);
v___f_3365_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__2___boxed), 10, 2);
lean_closure_set(v___f_3365_, 0, v_ctorName_3170_);
lean_closure_set(v___f_3365_, 1, v___x_3364_);
v___x_3366_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_3367_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0));
v___x_3368_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_3369_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3319_, v_options_3318_, v___x_3368_);
if (v___x_3369_ == 0)
{
lean_object* v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = l_Lean_trace_profiler;
v___x_3513_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_options_3318_, v___x_3512_);
if (v___x_3513_ == 0)
{
lean_object* v___x_3514_; 
lean_dec_ref(v___f_3365_);
lean_inc_ref(v___x_3322_);
v___x_3514_ = lean_infer_type(v___x_3322_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
if (lean_ptr_tag(v___x_3514_) == 0)
{
lean_object* v_a_3515_; lean_object* v___x_3516_; uint8_t v___x_3517_; lean_object* v___y_3518_; uint8_t v___y_3519_; 
v_a_3515_ = lean_ctor_get(v___x_3514_, 0);
lean_inc(v_a_3515_);
lean_dec_ref_known(v___x_3514_, 1);
v___x_3516_ = lean_box(0);
v___x_3517_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_3515_, v___x_3516_, v___x_3517_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3518_ = _res.v0;
v___y_3519_ = _res.v1;
}
if (v___y_3519_ == 0)
{
lean_object* v_snd_3520_; lean_object* v_fst_3521_; lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3551_; 
v_snd_3520_ = lean_ctor_get(v___y_3518_, 1);
v_fst_3521_ = lean_ctor_get(v___y_3518_, 0);
v_isSharedCheck_3551_ = !lean_is_exclusive(v___y_3518_);
if (v_isSharedCheck_3551_ == 0)
{
v___x_3523_ = v___y_3518_;
v_isShared_3524_ = v_isSharedCheck_3551_;
goto v_resetjp_3522_;
}
else
{
lean_inc(v_snd_3520_);
lean_inc(v_fst_3521_);
lean_dec(v___y_3518_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3551_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
lean_object* v_snd_3525_; lean_object* v___x_3527_; uint8_t v_isShared_3528_; uint8_t v_isSharedCheck_3549_; 
v_snd_3525_ = lean_ctor_get(v_snd_3520_, 1);
v_isSharedCheck_3549_ = !lean_is_exclusive(v_snd_3520_);
if (v_isSharedCheck_3549_ == 0)
{
lean_object* v_unused_3550_; 
v_unused_3550_ = lean_ctor_get(v_snd_3520_, 0);
lean_dec(v_unused_3550_);
v___x_3527_ = v_snd_3520_;
v_isShared_3528_ = v_isSharedCheck_3549_;
goto v_resetjp_3526_;
}
else
{
lean_inc(v_snd_3525_);
lean_dec(v_snd_3520_);
v___x_3527_ = lean_box(0);
v_isShared_3528_ = v_isSharedCheck_3549_;
goto v_resetjp_3526_;
}
v_resetjp_3526_:
{
lean_object* v___y_3529_; uint8_t v___y_3530_; 
lean_inc(v_snd_3525_);
lean_inc_ref(v_type_3183_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_3183_, v_snd_3525_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3529_ = _res.v0;
v___y_3530_ = _res.v1;
}
if (v___y_3530_ == 0)
{
uint8_t v___x_3531_; 
v___x_3531_ = lean_unbox(v___y_3529_);
lean_dec(v___y_3529_);
if (v___x_3531_ == 0)
{
lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3535_; 
lean_dec(v_fst_3521_);
lean_dec_ref(v___x_3322_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v___x_3532_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14);
v___x_3533_ = l_Lean_indentExpr(v_type_3183_);
if (v_isShared_3528_ == 0)
{
lean_ctor_set_tag(v___x_3527_, 8);
lean_ctor_set(v___x_3527_, 1, v___x_3533_);
lean_ctor_set(v___x_3527_, 0, v___x_3532_);
v___x_3535_ = v___x_3527_;
goto v_reusejp_3534_;
}
else
{
lean_object* v_reuseFailAlloc_3545_; 
v_reuseFailAlloc_3545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3545_, 0, v___x_3532_);
lean_ctor_set(v_reuseFailAlloc_3545_, 1, v___x_3533_);
v___x_3535_ = v_reuseFailAlloc_3545_;
goto v_reusejp_3534_;
}
v_reusejp_3534_:
{
lean_object* v___x_3536_; lean_object* v___x_3538_; 
v___x_3536_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16);
if (v_isShared_3524_ == 0)
{
lean_ctor_set_tag(v___x_3523_, 8);
lean_ctor_set(v___x_3523_, 1, v___x_3536_);
lean_ctor_set(v___x_3523_, 0, v___x_3535_);
v___x_3538_ = v___x_3523_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v___x_3535_);
lean_ctor_set(v_reuseFailAlloc_3544_, 1, v___x_3536_);
v___x_3538_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___y_3541_; uint8_t v___y_3542_; uint8_t v_tag_3543_; 
v___x_3539_ = l_Lean_indentExpr(v_snd_3525_);
v___x_3540_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3540_, 0, v___x_3538_);
lean_ctor_set(v___x_3540_, 1, v___x_3539_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v___x_3540_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3541_ = _res.v0;
v___y_3542_ = _res.v1;
}
v_tag_3543_ = 1;
struct lean_results_1 _res = {v___y_3541_, v_tag_3543_};
return _res;
}
}
}
else
{
lean_object* v___x_3546_; lean_object* v___x_3547_; 
lean_del_object(v___x_3527_);
lean_dec(v_snd_3525_);
lean_del_object(v___x_3523_);
v___x_3546_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(v___x_3322_, v_fst_3521_, v___x_3546_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3547_, 0, _res.v0);
}
lean_dec(v_fst_3521_);
v___y_3309_ = v___x_3547_;
goto v___jp_3308_;
}
}
else
{
uint8_t v_tag_3548_; 
lean_del_object(v___x_3527_);
lean_dec(v_snd_3525_);
lean_del_object(v___x_3523_);
lean_dec(v_fst_3521_);
lean_dec_ref(v___x_3322_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_tag_3548_ = 1;
struct lean_results_1 _res = {v___y_3529_, v_tag_3548_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3552_; 
lean_dec_ref(v___x_3322_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_tag_3552_ = 1;
struct lean_results_1 _res = {v___y_3518_, v_tag_3552_};
return _res;
}
}
else
{
lean_object* v_a_3553_; uint8_t v_tag_3554_; 
lean_dec_ref(v___x_3322_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_a_3553_ = lean_ctor_get(v___x_3514_, 0);
lean_inc(v_a_3553_);
lean_dec_ref_known(v___x_3514_, 1);
v_tag_3554_ = 1;
struct lean_results_1 _res = {v_a_3553_, v_tag_3554_};
return _res;
}
}
else
{
goto v___jp_3431_;
}
}
else
{
goto v___jp_3431_;
}
v___jp_3370_:
{
lean_object* v___x_3374_; double v___x_3375_; double v___x_3376_; double v___x_3377_; double v___x_3378_; double v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3374_ = lean_io_mono_nanos_now();
v___x_3375_ = lean_float_of_nat(v___y_3371_);
lean_dec(v___y_3371_);
v___x_3376_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3377_ = lean_float_div(v___x_3375_, v___x_3376_);
v___x_3378_ = lean_float_of_nat(v___x_3374_);
lean_dec(v___x_3374_);
v___x_3379_ = lean_float_div(v___x_3378_, v___x_3376_);
v___x_3380_ = lean_box_float(v___x_3377_);
v___x_3381_ = lean_box_float(v___x_3379_);
v___x_3382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3380_);
lean_ctor_set(v___x_3382_, 1, v___x_3381_);
v___x_3383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3383_, 0, v_a_3373_);
lean_ctor_set(v___x_3383_, 1, v___x_3382_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(v___x_3366_, v___x_3316_, v___x_3367_, v_options_3318_, v___x_3369_, v___y_3372_, v___f_3365_, v___x_3383_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3384_, 0, _res.v0);
}
v___y_3309_ = v___x_3384_;
goto v___jp_3308_;
}
v___jp_3385_:
{
lean_object* v___x_3389_; 
v___x_3389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3389_, 0, v_a_3388_);
v___y_3371_ = v___y_3386_;
v___y_3372_ = v___y_3387_;
v_a_3373_ = v___x_3389_;
goto v___jp_3370_;
}
v___jp_3390_:
{
lean_object* v_a_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3401_; 
v_a_3394_ = lean_ctor_get(v___y_3393_, 0);
v_isSharedCheck_3401_ = !lean_is_exclusive(v___y_3393_);
if (v_isSharedCheck_3401_ == 0)
{
v___x_3396_ = v___y_3393_;
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_a_3394_);
lean_dec(v___y_3393_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3399_; 
if (v_isShared_3397_ == 0)
{
lean_ctor_set_tag(v___x_3396_, 1);
v___x_3399_ = v___x_3396_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v_a_3394_);
v___x_3399_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
v___y_3371_ = v___y_3391_;
v___y_3372_ = v___y_3392_;
v_a_3373_ = v___x_3399_;
goto v___jp_3370_;
}
}
}
v___jp_3402_:
{
lean_object* v___x_3406_; double v___x_3407_; double v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; 
v___x_3406_ = lean_io_get_num_heartbeats();
v___x_3407_ = lean_float_of_nat(v___y_3404_);
lean_dec(v___y_3404_);
v___x_3408_ = lean_float_of_nat(v___x_3406_);
lean_dec(v___x_3406_);
v___x_3409_ = lean_box_float(v___x_3407_);
v___x_3410_ = lean_box_float(v___x_3408_);
v___x_3411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3411_, 0, v___x_3409_);
lean_ctor_set(v___x_3411_, 1, v___x_3410_);
v___x_3412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3412_, 0, v_a_3405_);
lean_ctor_set(v___x_3412_, 1, v___x_3411_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(v___x_3366_, v___x_3316_, v___x_3367_, v_options_3318_, v___x_3369_, v___y_3403_, v___f_3365_, v___x_3412_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3413_, 0, _res.v0);
}
v___y_3309_ = v___x_3413_;
goto v___jp_3308_;
}
v___jp_3414_:
{
lean_object* v___x_3418_; 
v___x_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3418_, 0, v_a_3417_);
v___y_3403_ = v___y_3415_;
v___y_3404_ = v___y_3416_;
v_a_3405_ = v___x_3418_;
goto v___jp_3402_;
}
v___jp_3419_:
{
lean_object* v_a_3423_; lean_object* v___x_3425_; uint8_t v_isShared_3426_; uint8_t v_isSharedCheck_3430_; 
v_a_3423_ = lean_ctor_get(v___y_3422_, 0);
v_isSharedCheck_3430_ = !lean_is_exclusive(v___y_3422_);
if (v_isSharedCheck_3430_ == 0)
{
v___x_3425_ = v___y_3422_;
v_isShared_3426_ = v_isSharedCheck_3430_;
goto v_resetjp_3424_;
}
else
{
lean_inc(v_a_3423_);
lean_dec(v___y_3422_);
v___x_3425_ = lean_box(0);
v_isShared_3426_ = v_isSharedCheck_3430_;
goto v_resetjp_3424_;
}
v_resetjp_3424_:
{
lean_object* v___x_3428_; 
if (v_isShared_3426_ == 0)
{
lean_ctor_set_tag(v___x_3425_, 1);
v___x_3428_ = v___x_3425_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v_a_3423_);
v___x_3428_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
v___y_3403_ = v___y_3420_;
v___y_3404_ = v___y_3421_;
v_a_3405_ = v___x_3428_;
goto v___jp_3402_;
}
}
}
v___jp_3431_:
{
lean_object* v___y_3432_; uint8_t v___y_3433_; lean_object* v___x_3434_; uint8_t v___x_3435_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(v___y_3180_);
v___y_3432_ = _res.v0;
v___y_3433_ = _res.v1;
}
v___x_3434_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3435_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_options_3318_, v___x_3434_);
if (v___x_3435_ == 0)
{
lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3436_ = lean_io_mono_nanos_now();
lean_inc_ref(v___x_3322_);
v___x_3437_ = lean_infer_type(v___x_3322_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
if (lean_ptr_tag(v___x_3437_) == 0)
{
lean_object* v_a_3438_; lean_object* v___x_3439_; uint8_t v___x_3440_; lean_object* v___y_3441_; uint8_t v___y_3442_; 
v_a_3438_ = lean_ctor_get(v___x_3437_, 0);
lean_inc(v_a_3438_);
lean_dec_ref_known(v___x_3437_, 1);
v___x_3439_ = lean_box(0);
v___x_3440_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_3438_, v___x_3439_, v___x_3440_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3441_ = _res.v0;
v___y_3442_ = _res.v1;
}
if (v___y_3442_ == 0)
{
lean_object* v_snd_3443_; lean_object* v_fst_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3472_; 
v_snd_3443_ = lean_ctor_get(v___y_3441_, 1);
v_fst_3444_ = lean_ctor_get(v___y_3441_, 0);
v_isSharedCheck_3472_ = !lean_is_exclusive(v___y_3441_);
if (v_isSharedCheck_3472_ == 0)
{
v___x_3446_ = v___y_3441_;
v_isShared_3447_ = v_isSharedCheck_3472_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_snd_3443_);
lean_inc(v_fst_3444_);
lean_dec(v___y_3441_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3472_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v_snd_3448_; lean_object* v___x_3450_; uint8_t v_isShared_3451_; uint8_t v_isSharedCheck_3470_; 
v_snd_3448_ = lean_ctor_get(v_snd_3443_, 1);
v_isSharedCheck_3470_ = !lean_is_exclusive(v_snd_3443_);
if (v_isSharedCheck_3470_ == 0)
{
lean_object* v_unused_3471_; 
v_unused_3471_ = lean_ctor_get(v_snd_3443_, 0);
lean_dec(v_unused_3471_);
v___x_3450_ = v_snd_3443_;
v_isShared_3451_ = v_isSharedCheck_3470_;
goto v_resetjp_3449_;
}
else
{
lean_inc(v_snd_3448_);
lean_dec(v_snd_3443_);
v___x_3450_ = lean_box(0);
v_isShared_3451_ = v_isSharedCheck_3470_;
goto v_resetjp_3449_;
}
v_resetjp_3449_:
{
lean_object* v___y_3452_; uint8_t v___y_3453_; 
lean_inc(v_snd_3448_);
lean_inc_ref(v_type_3183_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_3183_, v_snd_3448_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3452_ = _res.v0;
v___y_3453_ = _res.v1;
}
if (v___y_3453_ == 0)
{
uint8_t v___x_3454_; 
v___x_3454_ = lean_unbox(v___y_3452_);
lean_dec(v___y_3452_);
if (v___x_3454_ == 0)
{
lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3458_; 
lean_dec(v_fst_3444_);
lean_dec_ref(v___x_3322_);
v___x_3455_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14);
lean_inc_ref(v_type_3183_);
v___x_3456_ = l_Lean_indentExpr(v_type_3183_);
if (v_isShared_3451_ == 0)
{
lean_ctor_set_tag(v___x_3450_, 8);
lean_ctor_set(v___x_3450_, 1, v___x_3456_);
lean_ctor_set(v___x_3450_, 0, v___x_3455_);
v___x_3458_ = v___x_3450_;
goto v_reusejp_3457_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___x_3455_);
lean_ctor_set(v_reuseFailAlloc_3467_, 1, v___x_3456_);
v___x_3458_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3457_;
}
v_reusejp_3457_:
{
lean_object* v___x_3459_; lean_object* v___x_3461_; 
v___x_3459_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16);
if (v_isShared_3447_ == 0)
{
lean_ctor_set_tag(v___x_3446_, 8);
lean_ctor_set(v___x_3446_, 1, v___x_3459_);
lean_ctor_set(v___x_3446_, 0, v___x_3458_);
v___x_3461_ = v___x_3446_;
goto v_reusejp_3460_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v___x_3458_);
lean_ctor_set(v_reuseFailAlloc_3466_, 1, v___x_3459_);
v___x_3461_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3460_;
}
v_reusejp_3460_:
{
lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___y_3464_; uint8_t v___y_3465_; 
v___x_3462_ = l_Lean_indentExpr(v_snd_3448_);
v___x_3463_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3463_, 0, v___x_3461_);
lean_ctor_set(v___x_3463_, 1, v___x_3462_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v___x_3463_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3464_ = _res.v0;
v___y_3465_ = _res.v1;
}
v___y_3386_ = v___x_3436_;
v___y_3387_ = v___y_3432_;
v_a_3388_ = v___y_3464_;
goto v___jp_3385_;
}
}
}
else
{
lean_object* v___x_3468_; lean_object* v___x_3469_; 
lean_del_object(v___x_3450_);
lean_dec(v_snd_3448_);
lean_del_object(v___x_3446_);
v___x_3468_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(v___x_3322_, v_fst_3444_, v___x_3468_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3469_, 0, _res.v0);
}
lean_dec(v_fst_3444_);
v___y_3391_ = v___x_3436_;
v___y_3392_ = v___y_3432_;
v___y_3393_ = v___x_3469_;
goto v___jp_3390_;
}
}
else
{
lean_del_object(v___x_3450_);
lean_dec(v_snd_3448_);
lean_del_object(v___x_3446_);
lean_dec(v_fst_3444_);
lean_dec_ref(v___x_3322_);
v___y_3386_ = v___x_3436_;
v___y_3387_ = v___y_3432_;
v_a_3388_ = v___y_3452_;
goto v___jp_3385_;
}
}
}
}
else
{
lean_dec_ref(v___x_3322_);
v___y_3386_ = v___x_3436_;
v___y_3387_ = v___y_3432_;
v_a_3388_ = v___y_3441_;
goto v___jp_3385_;
}
}
else
{
lean_object* v_a_3473_; 
lean_dec_ref(v___x_3322_);
v_a_3473_ = lean_ctor_get(v___x_3437_, 0);
lean_inc(v_a_3473_);
lean_dec_ref_known(v___x_3437_, 1);
v___y_3386_ = v___x_3436_;
v___y_3387_ = v___y_3432_;
v_a_3388_ = v_a_3473_;
goto v___jp_3385_;
}
}
else
{
lean_object* v___x_3474_; lean_object* v___x_3475_; 
v___x_3474_ = lean_io_get_num_heartbeats();
lean_inc_ref(v___x_3322_);
v___x_3475_ = lean_infer_type(v___x_3322_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
if (lean_ptr_tag(v___x_3475_) == 0)
{
lean_object* v_a_3476_; lean_object* v___x_3477_; uint8_t v___x_3478_; lean_object* v___y_3479_; uint8_t v___y_3480_; 
v_a_3476_ = lean_ctor_get(v___x_3475_, 0);
lean_inc(v_a_3476_);
lean_dec_ref_known(v___x_3475_, 1);
v___x_3477_ = lean_box(0);
v___x_3478_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_3476_, v___x_3477_, v___x_3478_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3479_ = _res.v0;
v___y_3480_ = _res.v1;
}
if (v___y_3480_ == 0)
{
lean_object* v_snd_3481_; lean_object* v_fst_3482_; lean_object* v___x_3484_; uint8_t v_isShared_3485_; uint8_t v_isSharedCheck_3510_; 
v_snd_3481_ = lean_ctor_get(v___y_3479_, 1);
v_fst_3482_ = lean_ctor_get(v___y_3479_, 0);
v_isSharedCheck_3510_ = !lean_is_exclusive(v___y_3479_);
if (v_isSharedCheck_3510_ == 0)
{
v___x_3484_ = v___y_3479_;
v_isShared_3485_ = v_isSharedCheck_3510_;
goto v_resetjp_3483_;
}
else
{
lean_inc(v_snd_3481_);
lean_inc(v_fst_3482_);
lean_dec(v___y_3479_);
v___x_3484_ = lean_box(0);
v_isShared_3485_ = v_isSharedCheck_3510_;
goto v_resetjp_3483_;
}
v_resetjp_3483_:
{
lean_object* v_snd_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3508_; 
v_snd_3486_ = lean_ctor_get(v_snd_3481_, 1);
v_isSharedCheck_3508_ = !lean_is_exclusive(v_snd_3481_);
if (v_isSharedCheck_3508_ == 0)
{
lean_object* v_unused_3509_; 
v_unused_3509_ = lean_ctor_get(v_snd_3481_, 0);
lean_dec(v_unused_3509_);
v___x_3488_ = v_snd_3481_;
v_isShared_3489_ = v_isSharedCheck_3508_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_snd_3486_);
lean_dec(v_snd_3481_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3508_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v___y_3490_; uint8_t v___y_3491_; 
lean_inc(v_snd_3486_);
lean_inc_ref(v_type_3183_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_3183_, v_snd_3486_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3490_ = _res.v0;
v___y_3491_ = _res.v1;
}
if (v___y_3491_ == 0)
{
uint8_t v___x_3492_; 
v___x_3492_ = lean_unbox(v___y_3490_);
lean_dec(v___y_3490_);
if (v___x_3492_ == 0)
{
lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3496_; 
lean_dec(v_fst_3482_);
lean_dec_ref(v___x_3322_);
v___x_3493_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__14);
lean_inc_ref(v_type_3183_);
v___x_3494_ = l_Lean_indentExpr(v_type_3183_);
if (v_isShared_3489_ == 0)
{
lean_ctor_set_tag(v___x_3488_, 8);
lean_ctor_set(v___x_3488_, 1, v___x_3494_);
lean_ctor_set(v___x_3488_, 0, v___x_3493_);
v___x_3496_ = v___x_3488_;
goto v_reusejp_3495_;
}
else
{
lean_object* v_reuseFailAlloc_3505_; 
v_reuseFailAlloc_3505_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3505_, 0, v___x_3493_);
lean_ctor_set(v_reuseFailAlloc_3505_, 1, v___x_3494_);
v___x_3496_ = v_reuseFailAlloc_3505_;
goto v_reusejp_3495_;
}
v_reusejp_3495_:
{
lean_object* v___x_3497_; lean_object* v___x_3499_; 
v___x_3497_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__16);
if (v_isShared_3485_ == 0)
{
lean_ctor_set_tag(v___x_3484_, 8);
lean_ctor_set(v___x_3484_, 1, v___x_3497_);
lean_ctor_set(v___x_3484_, 0, v___x_3496_);
v___x_3499_ = v___x_3484_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v___x_3496_);
lean_ctor_set(v_reuseFailAlloc_3504_, 1, v___x_3497_);
v___x_3499_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___y_3502_; uint8_t v___y_3503_; 
v___x_3500_ = l_Lean_indentExpr(v_snd_3486_);
v___x_3501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___x_3499_);
lean_ctor_set(v___x_3501_, 1, v___x_3500_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v___x_3501_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3502_ = _res.v0;
v___y_3503_ = _res.v1;
}
v___y_3415_ = v___y_3432_;
v___y_3416_ = v___x_3474_;
v_a_3417_ = v___y_3502_;
goto v___jp_3414_;
}
}
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
lean_del_object(v___x_3488_);
lean_dec(v_snd_3486_);
lean_del_object(v___x_3484_);
v___x_3506_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__1(v___x_3322_, v_fst_3482_, v___x_3506_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3507_, 0, _res.v0);
}
lean_dec(v_fst_3482_);
v___y_3420_ = v___y_3432_;
v___y_3421_ = v___x_3474_;
v___y_3422_ = v___x_3507_;
goto v___jp_3419_;
}
}
else
{
lean_del_object(v___x_3488_);
lean_dec(v_snd_3486_);
lean_del_object(v___x_3484_);
lean_dec(v_fst_3482_);
lean_dec_ref(v___x_3322_);
v___y_3415_ = v___y_3432_;
v___y_3416_ = v___x_3474_;
v_a_3417_ = v___y_3490_;
goto v___jp_3414_;
}
}
}
}
else
{
lean_dec_ref(v___x_3322_);
v___y_3415_ = v___y_3432_;
v___y_3416_ = v___x_3474_;
v_a_3417_ = v___y_3479_;
goto v___jp_3414_;
}
}
else
{
lean_object* v_a_3511_; 
lean_dec_ref(v___x_3322_);
v_a_3511_ = lean_ctor_get(v___x_3475_, 0);
lean_inc(v_a_3511_);
lean_dec_ref_known(v___x_3475_, 1);
v___y_3415_ = v___y_3432_;
v___y_3416_ = v___x_3474_;
v_a_3417_ = v_a_3511_;
goto v___jp_3414_;
}
}
}
}
}
else
{
lean_object* v_toCold_3555_; lean_object* v_options_3556_; uint8_t v_hasTrace_3557_; 
lean_dec(v_ctorName_3170_);
lean_dec(v_us_3167_);
v_toCold_3555_ = lean_ctor_get(v___y_3179_, 0);
v_options_3556_ = lean_ctor_get(v_toCold_3555_, 2);
v_hasTrace_3557_ = lean_ctor_get_uint8(v_options_3556_, sizeof(void*)*1);
if (v_hasTrace_3557_ == 0)
{
lean_object* v_ref_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
lean_dec_ref(v___f_3172_);
v_ref_3558_ = lean_ctor_get(v___y_3179_, 2);
v___x_3559_ = l_Lean_SourceInfo_fromRef(v_ref_3558_, v_hasTrace_3557_);
v___x_3560_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18));
v___x_3561_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19));
lean_inc(v___x_3559_);
v___x_3562_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3562_, 0, v___x_3559_);
lean_ctor_set(v___x_3562_, 1, v___x_3561_);
v___x_3563_ = l_Lean_Syntax_node1(v___x_3559_, v___x_3560_, v___x_3562_);
lean_inc_ref(v_type_3183_);
v___x_3564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3564_, 0, v_type_3183_);
v___x_3565_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermAndSynthesize___boxed), 9, 2);
lean_closure_set(v___x_3565_, 0, v___x_3563_);
lean_closure_set(v___x_3565_, 1, v___x_3564_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___x_3565_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3566_, 0, _res.v0);
}
v___y_3304_ = v___x_3566_;
goto v___jp_3303_;
}
else
{
lean_object* v_ref_3567_; lean_object* v_inheritedTraceOptions_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; uint8_t v___x_3572_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v_a_3576_; lean_object* v___y_3589_; lean_object* v___y_3590_; lean_object* v_a_3591_; 
v_ref_3567_ = lean_ctor_get(v___y_3179_, 2);
v_inheritedTraceOptions_3568_ = lean_ctor_get(v_toCold_3555_, 11);
v___x_3569_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_3570_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg___closed__0));
v___x_3571_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_3572_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3568_, v_options_3556_, v___x_3571_);
if (v___x_3572_ == 0)
{
lean_object* v___x_3630_; uint8_t v___x_3631_; 
v___x_3630_ = l_Lean_trace_profiler;
v___x_3631_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_options_3556_, v___x_3630_);
if (v___x_3631_ == 0)
{
lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
lean_dec_ref(v___f_3172_);
v___x_3632_ = l_Lean_SourceInfo_fromRef(v_ref_3567_, v___x_3631_);
v___x_3633_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18));
v___x_3634_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19));
lean_inc(v___x_3632_);
v___x_3635_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3632_);
lean_ctor_set(v___x_3635_, 1, v___x_3634_);
v___x_3636_ = l_Lean_Syntax_node1(v___x_3632_, v___x_3633_, v___x_3635_);
lean_inc_ref(v_type_3183_);
v___x_3637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3637_, 0, v_type_3183_);
v___x_3638_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermAndSynthesize___boxed), 9, 2);
lean_closure_set(v___x_3638_, 0, v___x_3636_);
lean_closure_set(v___x_3638_, 1, v___x_3637_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___x_3638_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3639_, 0, _res.v0);
}
v___y_3304_ = v___x_3639_;
goto v___jp_3303_;
}
else
{
goto v___jp_3600_;
}
}
else
{
goto v___jp_3600_;
}
v___jp_3573_:
{
lean_object* v___x_3577_; double v___x_3578_; double v___x_3579_; double v___x_3580_; double v___x_3581_; double v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; 
v___x_3577_ = lean_io_mono_nanos_now();
v___x_3578_ = lean_float_of_nat(v___y_3574_);
lean_dec(v___y_3574_);
v___x_3579_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3580_ = lean_float_div(v___x_3578_, v___x_3579_);
v___x_3581_ = lean_float_of_nat(v___x_3577_);
lean_dec(v___x_3577_);
v___x_3582_ = lean_float_div(v___x_3581_, v___x_3579_);
v___x_3583_ = lean_box_float(v___x_3580_);
v___x_3584_ = lean_box_float(v___x_3582_);
v___x_3585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3585_, 0, v___x_3583_);
lean_ctor_set(v___x_3585_, 1, v___x_3584_);
v___x_3586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3586_, 0, v_a_3576_);
lean_ctor_set(v___x_3586_, 1, v___x_3585_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(v___x_3569_, v___x_3316_, v___x_3570_, v_options_3556_, v___x_3572_, v___y_3575_, v___f_3172_, v___x_3586_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3587_, 0, _res.v0);
}
v___y_3304_ = v___x_3587_;
goto v___jp_3303_;
}
v___jp_3588_:
{
lean_object* v___x_3592_; double v___x_3593_; double v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3592_ = lean_io_get_num_heartbeats();
v___x_3593_ = lean_float_of_nat(v___y_3589_);
lean_dec(v___y_3589_);
v___x_3594_ = lean_float_of_nat(v___x_3592_);
lean_dec(v___x_3592_);
v___x_3595_ = lean_box_float(v___x_3593_);
v___x_3596_ = lean_box_float(v___x_3594_);
v___x_3597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3597_, 0, v___x_3595_);
lean_ctor_set(v___x_3597_, 1, v___x_3596_);
v___x_3598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3598_, 0, v_a_3591_);
lean_ctor_set(v___x_3598_, 1, v___x_3597_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__6(v___x_3569_, v___x_3316_, v___x_3570_, v_options_3556_, v___x_3572_, v___y_3590_, v___f_3172_, v___x_3598_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___x_3599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3599_, 0, _res.v0);
}
v___y_3304_ = v___x_3599_;
goto v___jp_3303_;
}
v___jp_3600_:
{
lean_object* v___y_3601_; uint8_t v___y_3602_; lean_object* v___x_3603_; uint8_t v___x_3604_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault_spec__2___redArg(v___y_3180_);
v___y_3601_ = _res.v0;
v___y_3602_ = _res.v1;
}
v___x_3603_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3604_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_options_3556_, v___x_3603_);
if (v___x_3604_ == 0)
{
lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___y_3613_; uint8_t v___y_3614_; 
v___x_3605_ = lean_io_mono_nanos_now();
v___x_3606_ = l_Lean_SourceInfo_fromRef(v_ref_3567_, v___x_3604_);
v___x_3607_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18));
v___x_3608_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19));
lean_inc(v___x_3606_);
v___x_3609_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3609_, 0, v___x_3606_);
lean_ctor_set(v___x_3609_, 1, v___x_3608_);
v___x_3610_ = l_Lean_Syntax_node1(v___x_3606_, v___x_3607_, v___x_3609_);
lean_inc_ref(v_type_3183_);
v___x_3611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3611_, 0, v_type_3183_);
v___x_3612_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermAndSynthesize___boxed), 9, 2);
lean_closure_set(v___x_3612_, 0, v___x_3610_);
lean_closure_set(v___x_3612_, 1, v___x_3611_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___x_3612_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3613_ = _res.v0;
v___y_3614_ = _res.v1;
}
if (v___y_3614_ == 0)
{
lean_object* v___x_3615_; 
v___x_3615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3615_, 0, v___y_3613_);
v___y_3574_ = v___x_3605_;
v___y_3575_ = v___y_3601_;
v_a_3576_ = v___x_3615_;
goto v___jp_3573_;
}
else
{
lean_object* v___x_3616_; 
v___x_3616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3616_, 0, v___y_3613_);
v___y_3574_ = v___x_3605_;
v___y_3575_ = v___y_3601_;
v_a_3576_ = v___x_3616_;
goto v___jp_3573_;
}
}
else
{
lean_object* v___x_3617_; uint8_t v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___y_3626_; uint8_t v___y_3627_; 
v___x_3617_ = lean_io_get_num_heartbeats();
v___x_3618_ = 0;
v___x_3619_ = l_Lean_SourceInfo_fromRef(v_ref_3567_, v___x_3618_);
v___x_3620_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__18));
v___x_3621_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__19));
lean_inc(v___x_3619_);
v___x_3622_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3622_, 0, v___x_3619_);
lean_ctor_set(v___x_3622_, 1, v___x_3621_);
v___x_3623_ = l_Lean_Syntax_node1(v___x_3619_, v___x_3620_, v___x_3622_);
lean_inc_ref(v_type_3183_);
v___x_3624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3624_, 0, v_type_3183_);
v___x_3625_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermAndSynthesize___boxed), 9, 2);
lean_closure_set(v___x_3625_, 0, v___x_3623_);
lean_closure_set(v___x_3625_, 1, v___x_3624_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___x_3625_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3626_ = _res.v0;
v___y_3627_ = _res.v1;
}
if (v___y_3627_ == 0)
{
lean_object* v___x_3628_; 
v___x_3628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3628_, 0, v___y_3626_);
v___y_3589_ = v___x_3617_;
v___y_3590_ = v___y_3601_;
v_a_3591_ = v___x_3628_;
goto v___jp_3588_;
}
else
{
lean_object* v___x_3629_; 
v___x_3629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3629_, 0, v___y_3626_);
v___y_3589_ = v___x_3617_;
v___y_3590_ = v___y_3601_;
v_a_3591_ = v___x_3629_;
goto v___jp_3588_;
}
}
}
}
}
v___jp_3184_:
{
lean_object* v___x_3193_; uint8_t v___x_3194_; uint8_t v___x_3195_; lean_object* v___y_3196_; uint8_t v___y_3197_; 
v___x_3193_ = l_Array_append___redArg(v_xs_3168_, v___y_3188_);
lean_dec_ref(v___y_3188_);
v___x_3194_ = 0;
v___x_3195_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_3193_, v_type_3183_, v___x_3194_, v___y_3185_, v___y_3185_, v___x_3195_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_);
v___y_3196_ = _res.v0;
v___y_3197_ = _res.v1;
}
if (v___y_3197_ == 0)
{
lean_object* v___y_3198_; uint8_t v___y_3199_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3193_, v___y_3187_, v___x_3194_, v___y_3185_, v___x_3194_, v___y_3185_, v___x_3195_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_);
v___y_3198_ = _res.v0;
v___y_3199_ = _res.v1;
}
lean_dec_ref(v___x_3193_);
if (v___y_3199_ == 0)
{
lean_object* v___x_3200_; lean_object* v___x_3201_; uint8_t v_tag_3202_; 
v___x_3200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3200_, 0, v___y_3198_);
lean_ctor_set(v___x_3200_, 1, v___y_3186_);
v___x_3201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3201_, 0, v___y_3196_);
lean_ctor_set(v___x_3201_, 1, v___x_3200_);
v_tag_3202_ = 0;
struct lean_results_1 _res = {v___x_3201_, v_tag_3202_};
return _res;
}
else
{
uint8_t v_tag_3203_; 
lean_dec(v___y_3196_);
lean_dec(v___y_3186_);
v_tag_3203_ = 1;
struct lean_results_1 _res = {v___y_3198_, v_tag_3203_};
return _res;
}
}
else
{
uint8_t v_tag_3204_; 
lean_dec_ref(v___x_3193_);
lean_dec_ref(v___y_3187_);
lean_dec(v___y_3186_);
v_tag_3204_ = 1;
struct lean_results_1 _res = {v___y_3196_, v_tag_3204_};
return _res;
}
}
v___jp_3205_:
{
lean_object* v___x_3217_; lean_object* v___y_3218_; uint8_t v___y_3219_; 
v___x_3217_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3217_, 0, v___y_3214_);
lean_ctor_set(v___x_3217_, 1, v___y_3216_);
lean_inc(v___y_3207_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___y_3207_, v___x_3217_, v___y_3215_, v___y_3213_, v___y_3211_, v___y_3210_);
v___y_3218_ = _res.v0;
v___y_3219_ = _res.v1;
}
if (v___y_3219_ == 0)
{
lean_dec(v___y_3218_);
v___y_3185_ = v___y_3206_;
v___y_3186_ = v___y_3208_;
v___y_3187_ = v___y_3209_;
v___y_3188_ = v___y_3212_;
v___y_3189_ = v___y_3215_;
v___y_3190_ = v___y_3213_;
v___y_3191_ = v___y_3211_;
v___y_3192_ = v___y_3210_;
goto v___jp_3184_;
}
else
{
uint8_t v_tag_3220_; 
lean_dec_ref(v___y_3212_);
lean_dec_ref(v___y_3209_);
lean_dec(v___y_3208_);
lean_dec_ref(v_type_3183_);
lean_dec_ref(v_xs_3168_);
v_tag_3220_ = 1;
struct lean_results_1 _res = {v___y_3218_, v_tag_3220_};
return _res;
}
}
v___jp_3221_:
{
uint8_t v___x_3233_; 
v___x_3233_ = lean_nat_dec_eq(v___y_3223_, v___y_3232_);
lean_dec(v___y_3232_);
if (v___x_3233_ == 0)
{
lean_object* v___x_3234_; 
lean_dec_ref(v___y_3229_);
lean_dec_ref(v___y_3224_);
lean_dec(v___y_3223_);
lean_dec(v___y_3222_);
lean_dec_ref(v_type_3183_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v___x_3234_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__3, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__3_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__3);
return l_panic___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__2(v___x_3234_, v___y_3225_, v___y_3228_, v___y_3231_, v___y_3230_, v___y_3227_, v___y_3226_);
}
else
{
lean_object* v_toCold_3237_; lean_object* v_options_3238_; uint8_t v_hasTrace_3239_; 
v_toCold_3237_ = lean_ctor_get(v___y_3227_, 0);
v_options_3238_ = lean_ctor_get(v_toCold_3237_, 2);
v_hasTrace_3239_ = lean_ctor_get_uint8(v_options_3238_, sizeof(void*)*1);
if (v_hasTrace_3239_ == 0)
{
lean_dec(v___y_3223_);
lean_dec(v___x_3169_);
v___y_3185_ = v___x_3233_;
v___y_3186_ = v___y_3222_;
v___y_3187_ = v___y_3224_;
v___y_3188_ = v___y_3229_;
v___y_3189_ = v___y_3231_;
v___y_3190_ = v___y_3230_;
v___y_3191_ = v___y_3227_;
v___y_3192_ = v___y_3226_;
goto v___jp_3184_;
}
else
{
lean_object* v_inheritedTraceOptions_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; uint8_t v___x_3243_; 
v_inheritedTraceOptions_3240_ = lean_ctor_get(v_toCold_3237_, 11);
v___x_3241_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_3242_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_3243_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3240_, v_options_3238_, v___x_3242_);
if (v___x_3243_ == 0)
{
lean_dec(v___y_3223_);
lean_dec(v___x_3169_);
v___y_3185_ = v___x_3233_;
v___y_3186_ = v___y_3222_;
v___y_3187_ = v___y_3224_;
v___y_3188_ = v___y_3229_;
v___y_3189_ = v___y_3231_;
v___y_3190_ = v___y_3230_;
v___y_3191_ = v___y_3227_;
v___y_3192_ = v___y_3226_;
goto v___jp_3184_;
}
else
{
lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; uint8_t v___x_3248_; 
v___x_3244_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__5, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__5_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__5);
v___x_3245_ = lean_unsigned_to_nat(30u);
lean_inc_ref(v___y_3224_);
v___x_3246_ = l_Lean_inlineExpr(v___y_3224_, v___x_3245_);
v___x_3247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3244_);
lean_ctor_set(v___x_3247_, 1, v___x_3246_);
v___x_3248_ = lean_nat_dec_eq(v___y_3223_, v___x_3169_);
lean_dec(v___x_3169_);
lean_dec(v___y_3223_);
if (v___x_3248_ == 0)
{
lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; 
v___x_3249_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__7, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__7_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__7);
lean_inc_ref(v___y_3229_);
v___x_3250_ = lean_array_to_list(v___y_3229_);
v___x_3251_ = lean_box(0);
v___x_3252_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__3(v___x_3250_, v___x_3251_);
v___x_3253_ = l_Lean_MessageData_ofList(v___x_3252_);
v___x_3254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3254_, 0, v___x_3249_);
lean_ctor_set(v___x_3254_, 1, v___x_3253_);
v___x_3255_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__9, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__9_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__9);
v___x_3256_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3256_, 0, v___x_3254_);
lean_ctor_set(v___x_3256_, 1, v___x_3255_);
v___y_3206_ = v___x_3233_;
v___y_3207_ = v___x_3241_;
v___y_3208_ = v___y_3222_;
v___y_3209_ = v___y_3224_;
v___y_3210_ = v___y_3226_;
v___y_3211_ = v___y_3227_;
v___y_3212_ = v___y_3229_;
v___y_3213_ = v___y_3230_;
v___y_3214_ = v___x_3247_;
v___y_3215_ = v___y_3231_;
v___y_3216_ = v___x_3256_;
goto v___jp_3205_;
}
else
{
lean_object* v___x_3257_; 
v___x_3257_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__10, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__10_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__10);
v___y_3206_ = v___x_3233_;
v___y_3207_ = v___x_3241_;
v___y_3208_ = v___y_3222_;
v___y_3209_ = v___y_3224_;
v___y_3210_ = v___y_3226_;
v___y_3211_ = v___y_3227_;
v___y_3212_ = v___y_3229_;
v___y_3213_ = v___y_3230_;
v___y_3214_ = v___x_3247_;
v___y_3215_ = v___y_3231_;
v___y_3216_ = v___x_3257_;
goto v___jp_3205_;
}
}
}
}
}
v___jp_3258_:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; 
v___x_3267_ = lean_box(1);
lean_inc_ref(v___y_3260_);
v___x_3268_ = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_collectUsedLocalsInsts(v___x_3267_, v_localInst2Index_3174_, v___y_3260_);
v___x_3269_ = lean_array_get_size(v___y_3266_);
if (!lean_is_scalar(v___x_3268_))
{
lean_object* v_size_3270_; 
v_size_3270_ = lean_ctor_get(v___x_3268_, 0);
lean_inc(v_size_3270_);
v___y_3222_ = v___x_3268_;
v___y_3223_ = v___x_3269_;
v___y_3224_ = v___y_3260_;
v___y_3225_ = v___y_3259_;
v___y_3226_ = v___y_3261_;
v___y_3227_ = v___y_3263_;
v___y_3228_ = v___y_3262_;
v___y_3229_ = v___y_3266_;
v___y_3230_ = v___y_3264_;
v___y_3231_ = v___y_3265_;
v___y_3232_ = v_size_3270_;
goto v___jp_3221_;
}
else
{
lean_inc(v___x_3169_);
v___y_3222_ = v___x_3268_;
v___y_3223_ = v___x_3269_;
v___y_3224_ = v___y_3260_;
v___y_3225_ = v___y_3259_;
v___y_3226_ = v___y_3261_;
v___y_3227_ = v___y_3263_;
v___y_3228_ = v___y_3262_;
v___y_3229_ = v___y_3266_;
v___y_3230_ = v___y_3264_;
v___y_3231_ = v___y_3265_;
v___y_3232_ = v___x_3169_;
goto v___jp_3221_;
}
}
v___jp_3271_:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; uint8_t v___x_3281_; 
v___x_3279_ = lean_array_get_size(v_insts_3173_);
v___x_3280_ = lean_mk_empty_array_with_capacity(v___x_3169_);
v___x_3281_ = lean_nat_dec_lt(v___x_3169_, v___x_3279_);
if (v___x_3281_ == 0)
{
v___y_3259_ = v___y_3273_;
v___y_3260_ = v___y_3272_;
v___y_3261_ = v___y_3278_;
v___y_3262_ = v___y_3274_;
v___y_3263_ = v___y_3277_;
v___y_3264_ = v___y_3276_;
v___y_3265_ = v___y_3275_;
v___y_3266_ = v___x_3280_;
goto v___jp_3258_;
}
else
{
lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; size_t v___x_3285_; size_t v___x_3286_; lean_object* v___x_3287_; 
v___x_3282_ = lean_box(1);
lean_inc_ref(v___x_3280_);
v___x_3283_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_3282_, v___x_3280_);
lean_inc_ref(v___y_3272_);
v___x_3284_ = l_Lean_collectFVars(v___x_3283_, v___y_3272_);
v___x_3285_ = ((size_t)0ULL);
v___x_3286_ = lean_usize_of_nat(v___x_3279_);
v___x_3287_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__5(v___x_3284_, v_insts_3173_, v___x_3285_, v___x_3286_, v___x_3280_);
lean_dec_ref(v___x_3284_);
v___y_3259_ = v___y_3273_;
v___y_3260_ = v___y_3272_;
v___y_3261_ = v___y_3278_;
v___y_3262_ = v___y_3274_;
v___y_3263_ = v___y_3277_;
v___y_3264_ = v___y_3276_;
v___y_3265_ = v___y_3275_;
v___y_3266_ = v___x_3287_;
goto v___jp_3258_;
}
}
v___jp_3288_:
{
lean_object* v___y_3290_; uint8_t v___y_3291_; 
lean_inc_ref(v_val_3289_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_solveMVarsWithDefault(v_val_3289_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3290_ = _res.v0;
v___y_3291_ = _res.v1;
}
if (v___y_3291_ == 0)
{
lean_object* v___y_3292_; uint8_t v___y_3293_; uint8_t v___x_3294_; 
lean_dec(v___y_3290_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__1___redArg(v_val_3289_, v___y_3178_);
v___y_3292_ = _res.v0;
v___y_3293_ = _res.v1;
}
v___x_3294_ = l_Lean_Expr_hasMVar(v___y_3292_);
if (v___x_3294_ == 0)
{
v___y_3272_ = v___y_3292_;
v___y_3273_ = v___y_3175_;
v___y_3274_ = v___y_3176_;
v___y_3275_ = v___y_3177_;
v___y_3276_ = v___y_3178_;
v___y_3277_ = v___y_3179_;
v___y_3278_ = v___y_3180_;
goto v___jp_3271_;
}
else
{
lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___y_3299_; uint8_t v___y_3300_; uint8_t v_tag_3301_; 
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v___x_3295_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__12, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__12_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___closed__12);
v___x_3296_ = lean_unsigned_to_nat(30u);
v___x_3297_ = l_Lean_inlineExprTrailing(v___y_3292_, v___x_3296_);
v___x_3298_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3295_);
lean_ctor_set(v___x_3298_, 1, v___x_3297_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1___redArg(v___x_3298_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
v___y_3299_ = _res.v0;
v___y_3300_ = _res.v1;
}
v_tag_3301_ = 1;
struct lean_results_1 _res = {v___y_3299_, v_tag_3301_};
return _res;
}
}
else
{
uint8_t v_tag_3302_; 
lean_dec_ref(v_val_3289_);
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_tag_3302_ = 1;
struct lean_results_1 _res = {v___y_3290_, v_tag_3302_};
return _res;
}
}
v___jp_3303_:
{
if (lean_ptr_tag(v___y_3304_) == 0)
{
lean_object* v_a_3305_; 
v_a_3305_ = lean_ctor_get(v___y_3304_, 0);
lean_inc(v_a_3305_);
lean_dec_ref_known(v___y_3304_, 1);
v_val_3289_ = v_a_3305_;
goto v___jp_3288_;
}
else
{
lean_object* v_a_3306_; uint8_t v_tag_3307_; 
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_a_3306_ = lean_ctor_get(v___y_3304_, 0);
lean_inc(v_a_3306_);
lean_dec_ref_known(v___y_3304_, 1);
v_tag_3307_ = 1;
struct lean_results_1 _res = {v_a_3306_, v_tag_3307_};
return _res;
}
}
v___jp_3308_:
{
if (lean_ptr_tag(v___y_3309_) == 0)
{
lean_object* v_a_3310_; 
v_a_3310_ = lean_ctor_get(v___y_3309_, 0);
lean_inc(v_a_3310_);
lean_dec_ref_known(v___y_3309_, 1);
v_val_3289_ = v_a_3310_;
goto v___jp_3288_;
}
else
{
lean_object* v_a_3311_; uint8_t v_tag_3312_; 
lean_dec_ref(v_type_3183_);
lean_dec(v_localInst2Index_3174_);
lean_dec(v___x_3169_);
lean_dec_ref(v_xs_3168_);
v_a_3311_ = lean_ctor_get(v___y_3309_, 0);
lean_inc(v_a_3311_);
lean_dec_ref_known(v___y_3309_, 1);
v_tag_3312_ = 1;
struct lean_results_1 _res = {v_a_3311_, v_tag_3312_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___boxed(lean_object* v_inductiveTypeName_3640_, lean_object* v_us_3641_, lean_object* v_xs_3642_, lean_object* v___x_3643_, lean_object* v_ctorName_3644_, lean_object* v___x_3645_, lean_object* v___f_3646_, lean_object* v_insts_3647_, lean_object* v_localInst2Index_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_){
_start:
{
lean_object* v_res_3656_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6(v_inductiveTypeName_3640_, v_us_3641_, v_xs_3642_, v___x_3643_, v_ctorName_3644_, v___x_3645_, v___f_3646_, v_insts_3647_, v_localInst2Index_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_);
v_res_3656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3656_, 0, _res.v0);
}
lean_dec(v___y_3654_);
lean_dec_ref(v___y_3653_);
lean_dec(v___y_3652_);
lean_dec_ref(v___y_3651_);
lean_dec(v___y_3650_);
lean_dec_ref(v___y_3649_);
lean_dec_ref(v_insts_3647_);
lean_dec_ref(v___x_3645_);
return v_res_3656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___lam__0(lean_object* v_k_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_){
_start:
{
lean_object* v___x_3665_; 
lean_inc(v___y_3659_);
lean_inc_ref(v___y_3658_);
v___x_3665_ = lean_apply_7(v_k_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3665_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3665_);
lean_dec_ref(v___x_3665_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___lam__0___boxed(lean_object* v_k_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_){
_start:
{
lean_object* v_res_3674_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___lam__0(v_k_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_);
v_res_3674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3674_, 0, _res.v0);
}
lean_dec(v___y_3668_);
lean_dec_ref(v___y_3667_);
return v_res_3674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg(lean_object* v_bs_3675_, lean_object* v_k_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_){
_start:
{
lean_object* v___f_3684_; lean_object* v___y_3685_; uint8_t v___y_3686_; 
lean_inc(v___y_3678_);
lean_inc_ref(v___y_3677_);
v___f_3684_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3684_, 0, v_k_3676_);
lean_closure_set(v___f_3684_, 1, v___y_3677_);
lean_closure_set(v___f_3684_, 2, v___y_3678_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_3675_, v___f_3684_, v___y_3679_, v___y_3680_, v___y_3681_, v___y_3682_);
v___y_3685_ = _res.v0;
v___y_3686_ = _res.v1;
}
if (v___y_3686_ == 0)
{
struct lean_results_1 _res = {v___y_3685_, v___y_3686_};
return _res;
}
else
{
uint8_t v_tag_3687_; 
v_tag_3687_ = 1;
struct lean_results_1 _res = {v___y_3685_, v_tag_3687_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg___boxed(lean_object* v_bs_3688_, lean_object* v_k_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_){
_start:
{
lean_object* v_res_3697_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg(v_bs_3688_, v_k_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_);
v_res_3697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3697_, 0, _res.v0);
}
lean_dec(v___y_3695_);
lean_dec_ref(v___y_3694_);
lean_dec(v___y_3693_);
lean_dec_ref(v___y_3692_);
lean_dec(v___y_3691_);
lean_dec_ref(v___y_3690_);
lean_dec_ref(v_bs_3688_);
return v_res_3697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__9(size_t v_sz_3698_, size_t v_i_3699_, lean_object* v_bs_3700_){
_start:
{
uint8_t v___x_3701_; 
v___x_3701_ = lean_usize_dec_lt(v_i_3699_, v_sz_3698_);
if (v___x_3701_ == 0)
{
return v_bs_3700_;
}
else
{
lean_object* v_v_3702_; lean_object* v___x_3703_; lean_object* v_bs_x27_3704_; lean_object* v___x_3705_; uint8_t v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; size_t v___x_3709_; size_t v___x_3710_; lean_object* v___x_3711_; 
v_v_3702_ = lean_array_uget(v_bs_3700_, v_i_3699_);
v___x_3703_ = lean_unsigned_to_nat(0u);
v_bs_x27_3704_ = lean_array_uset(v_bs_3700_, v_i_3699_, v___x_3703_);
v___x_3705_ = l_Lean_Expr_fvarId_x21(v_v_3702_);
lean_dec(v_v_3702_);
v___x_3706_ = 1;
v___x_3707_ = lean_box(v___x_3706_);
v___x_3708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3708_, 0, v___x_3705_);
lean_ctor_set(v___x_3708_, 1, v___x_3707_);
v___x_3709_ = ((size_t)1ULL);
v___x_3710_ = lean_usize_add(v_i_3699_, v___x_3709_);
v___x_3711_ = lean_array_uset(v_bs_x27_3704_, v_i_3699_, v___x_3708_);
v_i_3699_ = v___x_3710_;
v_bs_3700_ = v___x_3711_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__9___boxed(lean_object* v_sz_3713_, lean_object* v_i_3714_, lean_object* v_bs_3715_){
_start:
{
size_t v_sz_boxed_3716_; size_t v_i_boxed_3717_; lean_object* v_res_3718_; 
v_sz_boxed_3716_ = lean_unbox_usize(v_sz_3713_);
lean_dec(v_sz_3713_);
v_i_boxed_3717_ = lean_unbox_usize(v_i_3714_);
lean_dec(v_i_3714_);
v_res_3718_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__9(v_sz_boxed_3716_, v_i_boxed_3717_, v_bs_3715_);
return v_res_3718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg(lean_object* v_bs_3719_, lean_object* v_k_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_){
_start:
{
size_t v_sz_3728_; size_t v___x_3729_; lean_object* v___x_3730_; lean_object* v___y_3731_; uint8_t v___y_3732_; 
v_sz_3728_ = lean_array_size(v_bs_3719_);
v___x_3729_ = ((size_t)0ULL);
v___x_3730_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__9(v_sz_3728_, v___x_3729_, v_bs_3719_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg(v___x_3730_, v_k_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_);
v___y_3731_ = _res.v0;
v___y_3732_ = _res.v1;
}
lean_dec_ref(v___x_3730_);
struct lean_results_1 _res = {v___y_3731_, v___y_3732_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg___boxed(lean_object* v_bs_3733_, lean_object* v_k_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_){
_start:
{
lean_object* v_res_3742_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg(v_bs_3733_, v_k_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_);
v_res_3742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3742_, 0, _res.v0);
}
lean_dec(v___y_3740_);
lean_dec_ref(v___y_3739_);
lean_dec(v___y_3738_);
lean_dec_ref(v___y_3737_);
lean_dec(v___y_3736_);
lean_dec_ref(v___y_3735_);
return v_res_3742_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__3(lean_object* v_numParams_3743_, lean_object* v_inductiveTypeName_3744_, lean_object* v_us_3745_, lean_object* v_ctorName_3746_, lean_object* v___f_3747_, uint8_t v_addHypotheses_3748_, lean_object* v_xs_3749_, lean_object* v_x_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_){
_start:
{
lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___f_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; 
v___x_3758_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_xs_3749_, 2);
v___x_3759_ = l_Array_toSubarray___redArg(v_xs_3749_, v___x_3758_, v_numParams_3743_);
v___x_3760_ = l_Subarray_copy___redArg(v___x_3759_);
lean_inc_ref(v___x_3760_);
v___f_3761_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__6___boxed), 16, 7);
lean_closure_set(v___f_3761_, 0, v_inductiveTypeName_3744_);
lean_closure_set(v___f_3761_, 1, v_us_3745_);
lean_closure_set(v___f_3761_, 2, v_xs_3749_);
lean_closure_set(v___f_3761_, 3, v___x_3758_);
lean_closure_set(v___f_3761_, 4, v_ctorName_3746_);
lean_closure_set(v___f_3761_, 5, v___x_3760_);
lean_closure_set(v___f_3761_, 6, v___f_3747_);
v___x_3762_ = lean_box(v_addHypotheses_3748_);
v___x_3763_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParams___boxed), 11, 4);
lean_closure_set(v___x_3763_, 0, v___x_3762_);
lean_closure_set(v___x_3763_, 1, lean_box(0));
lean_closure_set(v___x_3763_, 2, v___x_3760_);
lean_closure_set(v___x_3763_, 3, v___f_3761_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg(v_xs_3749_, v___x_3763_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__3___boxed(lean_object* v_numParams_3766_, lean_object* v_inductiveTypeName_3767_, lean_object* v_us_3768_, lean_object* v_ctorName_3769_, lean_object* v___f_3770_, lean_object* v_addHypotheses_3771_, lean_object* v_xs_3772_, lean_object* v_x_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_){
_start:
{
uint8_t v_addHypotheses_boxed_3781_; lean_object* v_res_3782_; 
v_addHypotheses_boxed_3781_ = lean_unbox(v_addHypotheses_3771_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__3(v_numParams_3766_, v_inductiveTypeName_3767_, v_us_3768_, v_ctorName_3769_, v___f_3770_, v_addHypotheses_boxed_3781_, v_xs_3772_, v_x_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_);
v_res_3782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3782_, 0, _res.v0);
}
lean_dec(v___y_3779_);
lean_dec_ref(v___y_3778_);
lean_dec(v___y_3777_);
lean_dec_ref(v___y_3776_);
lean_dec(v___y_3775_);
lean_dec_ref(v___y_3774_);
lean_dec_ref(v_x_3773_);
return v_res_3782_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__0(lean_object* v_a_3783_, lean_object* v_a_3784_){
_start:
{
if (!lean_is_scalar(v_a_3783_))
{
lean_object* v_head_3786_; lean_object* v_tail_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3796_; 
v_head_3786_ = lean_ctor_get(v_a_3783_, 0);
v_tail_3787_ = lean_ctor_get(v_a_3783_, 1);
v_isSharedCheck_3796_ = !lean_is_exclusive(v_a_3783_);
if (v_isSharedCheck_3796_ == 0)
{
v___x_3789_ = v_a_3783_;
v_isShared_3790_ = v_isSharedCheck_3796_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_tail_3787_);
lean_inc(v_head_3786_);
lean_dec(v_a_3783_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3796_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v___x_3791_; lean_object* v___x_3793_; 
v___x_3791_ = l_Lean_Level_param___override(v_head_3786_);
if (v_isShared_3790_ == 0)
{
lean_ctor_set(v___x_3789_, 1, v_a_3784_);
lean_ctor_set(v___x_3789_, 0, v___x_3791_);
v___x_3793_ = v___x_3789_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v___x_3791_);
lean_ctor_set(v_reuseFailAlloc_3795_, 1, v_a_3784_);
v___x_3793_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
v_a_3783_ = v_tail_3787_;
v_a_3784_ = v___x_3793_;
goto _start;
}
}
}
else
{
lean_object* v___x_3785_; 
v___x_3785_ = l_List_reverse___redArg(v_a_3784_);
return v___x_3785_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue(lean_object* v_inductiveTypeName_3798_, lean_object* v_ctorName_3799_, uint8_t v_addHypotheses_3800_, lean_object* v_indVal_3801_, lean_object* v_a_3802_, lean_object* v_a_3803_, lean_object* v_a_3804_, lean_object* v_a_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_){
_start:
{
lean_object* v_toConstantVal_3809_; lean_object* v_numParams_3810_; lean_object* v_levelParams_3811_; lean_object* v_type_3812_; lean_object* v___f_3813_; lean_object* v___x_3814_; lean_object* v_us_3815_; lean_object* v___x_3816_; lean_object* v___f_3817_; uint8_t v___x_3818_; 
v_toConstantVal_3809_ = lean_ctor_get(v_indVal_3801_, 0);
lean_inc_ref(v_toConstantVal_3809_);
v_numParams_3810_ = lean_ctor_get(v_indVal_3801_, 1);
lean_inc(v_numParams_3810_);
lean_dec_ref(v_indVal_3801_);
v_levelParams_3811_ = lean_ctor_get(v_toConstantVal_3809_, 1);
lean_inc(v_levelParams_3811_);
v_type_3812_ = lean_ctor_get(v_toConstantVal_3809_, 2);
lean_inc_ref(v_type_3812_);
lean_dec_ref(v_toConstantVal_3809_);
v___f_3813_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___closed__0));
v___x_3814_ = lean_box(0);
v_us_3815_ = l_List_mapTR_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__0(v_levelParams_3811_, v___x_3814_);
v___x_3816_ = lean_box(v_addHypotheses_3800_);
v___f_3817_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___lam__3___boxed), 15, 6);
lean_closure_set(v___f_3817_, 0, v_numParams_3810_);
lean_closure_set(v___f_3817_, 1, v_inductiveTypeName_3798_);
lean_closure_set(v___f_3817_, 2, v_us_3815_);
lean_closure_set(v___f_3817_, 3, v_ctorName_3799_);
lean_closure_set(v___f_3817_, 4, v___f_3813_);
lean_closure_set(v___f_3817_, 5, v___x_3816_);
v___x_3818_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__9___redArg(v_type_3812_, v___f_3817_, v___x_3818_, v___x_3818_, v_a_3802_, v_a_3803_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___boxed(lean_object* v_inductiveTypeName_3821_, lean_object* v_ctorName_3822_, lean_object* v_addHypotheses_3823_, lean_object* v_indVal_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_){
_start:
{
uint8_t v_addHypotheses_boxed_3832_; lean_object* v_res_3833_; 
v_addHypotheses_boxed_3832_ = lean_unbox(v_addHypotheses_3823_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue(v_inductiveTypeName_3821_, v_ctorName_3822_, v_addHypotheses_boxed_3832_, v_indVal_3824_, v_a_3825_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_, v_a_3830_);
v_res_3833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3833_, 0, _res.v0);
}
lean_dec(v_a_3830_);
lean_dec_ref(v_a_3829_);
lean_dec(v_a_3828_);
lean_dec_ref(v_a_3827_);
lean_dec(v_a_3826_);
lean_dec_ref(v_a_3825_);
return v_res_3833_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4(lean_object* v_00_u03b2_3834_, lean_object* v_k_3835_, lean_object* v_t_3836_){
_start:
{
uint8_t v___x_3837_; 
v___x_3837_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___redArg(v_k_3835_, v_t_3836_);
return v___x_3837_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4___boxed(lean_object* v_00_u03b2_3838_, lean_object* v_k_3839_, lean_object* v_t_3840_){
_start:
{
uint8_t v_res_3841_; lean_object* v_r_3842_; 
v_res_3841_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__4(v_00_u03b2_3838_, v_k_3839_, v_t_3840_);
lean_dec(v_t_3840_);
lean_dec(v_k_3839_);
v_r_3842_ = lean_box(v_res_3841_);
return v_r_3842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10(lean_object* v_00_u03b1_3843_, lean_object* v_bs_3844_, lean_object* v_k_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_){
_start:
{
return l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___redArg(v_bs_3844_, v_k_3845_, v___y_3846_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_, v___y_3851_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10___boxed(lean_object* v_00_u03b1_3855_, lean_object* v_bs_3856_, lean_object* v_k_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_){
_start:
{
lean_object* v_res_3865_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8_spec__10(v_00_u03b1_3855_, v_bs_3856_, v_k_3857_, v___y_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_);
v_res_3865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3865_, 0, _res.v0);
}
lean_dec(v___y_3863_);
lean_dec_ref(v___y_3862_);
lean_dec(v___y_3861_);
lean_dec_ref(v___y_3860_);
lean_dec(v___y_3859_);
lean_dec_ref(v___y_3858_);
lean_dec_ref(v_bs_3856_);
return v_res_3865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8(lean_object* v_00_u03b1_3866_, lean_object* v_bs_3867_, lean_object* v_k_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_){
_start:
{
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___redArg(v_bs_3867_, v_k_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_, v___y_3874_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8___boxed(lean_object* v_00_u03b1_3878_, lean_object* v_bs_3879_, lean_object* v_k_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_){
_start:
{
lean_object* v_res_3888_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue_spec__8(v_00_u03b1_3878_, v_bs_3879_, v_k_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_);
v_res_3888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3888_, 0, _res.v0);
}
lean_dec(v___y_3886_);
lean_dec_ref(v___y_3885_);
lean_dec(v___y_3884_);
lean_dec_ref(v___y_3883_);
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
return v_res_3888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg(lean_object* v_name_3889_, lean_object* v_levelParams_3890_, lean_object* v_type_3891_, lean_object* v_value_3892_, lean_object* v_hints_3893_, lean_object* v___y_3894_){
_start:
{
lean_object* v___x_3896_; uint8_t v___y_3898_; lean_object* v_env_3906_; uint8_t v___x_3907_; 
v___x_3896_ = lean_st_ref_get(v___y_3894_);
v_env_3906_ = lean_ctor_get(v___x_3896_, 0);
lean_inc_ref_n(v_env_3906_, 2);
lean_dec(v___x_3896_);
v___x_3907_ = l_Lean_Environment_hasUnsafe(v_env_3906_, v_type_3891_);
if (v___x_3907_ == 0)
{
uint8_t v___x_3908_; 
v___x_3908_ = l_Lean_Environment_hasUnsafe(v_env_3906_, v_value_3892_);
if (v___x_3908_ == 0)
{
uint8_t v___x_3909_; 
v___x_3909_ = 1;
v___y_3898_ = v___x_3909_;
goto v___jp_3897_;
}
else
{
goto v___jp_3904_;
}
}
else
{
lean_dec_ref(v_env_3906_);
goto v___jp_3904_;
}
v___jp_3897_:
{
lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; uint8_t v_tag_3903_; 
lean_inc(v_name_3889_);
v___x_3899_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3899_, 0, v_name_3889_);
lean_ctor_set(v___x_3899_, 1, v_levelParams_3890_);
lean_ctor_set(v___x_3899_, 2, v_type_3891_);
v___x_3900_ = lean_box(0);
v___x_3901_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3901_, 0, v_name_3889_);
lean_ctor_set(v___x_3901_, 1, v___x_3900_);
v___x_3902_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3902_, 0, v___x_3899_);
lean_ctor_set(v___x_3902_, 1, v_value_3892_);
lean_ctor_set(v___x_3902_, 2, v_hints_3893_);
lean_ctor_set(v___x_3902_, 3, v___x_3901_);
lean_ctor_set_uint8(v___x_3902_, sizeof(void*)*4, v___y_3898_);
v_tag_3903_ = 0;
struct lean_results_1 _res = {v___x_3902_, v_tag_3903_};
return _res;
}
v___jp_3904_:
{
uint8_t v___x_3905_; 
v___x_3905_ = 0;
v___y_3898_ = v___x_3905_;
goto v___jp_3897_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg___boxed(lean_object* v_name_3910_, lean_object* v_levelParams_3911_, lean_object* v_type_3912_, lean_object* v_value_3913_, lean_object* v_hints_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_){
_start:
{
lean_object* v_res_3917_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg(v_name_3910_, v_levelParams_3911_, v_type_3912_, v_value_3913_, v_hints_3914_, v___y_3915_);
v_res_3917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3917_, 0, _res.v0);
}
lean_dec(v___y_3915_);
return v_res_3917_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0(lean_object* v_name_3918_, lean_object* v_levelParams_3919_, lean_object* v_type_3920_, lean_object* v_value_3921_, lean_object* v_hints_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg(v_name_3918_, v_levelParams_3919_, v_type_3920_, v_value_3921_, v_hints_3922_, v___y_3928_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___boxed(lean_object* v_name_3932_, lean_object* v_levelParams_3933_, lean_object* v_type_3934_, lean_object* v_value_3935_, lean_object* v_hints_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_){
_start:
{
lean_object* v_res_3944_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0(v_name_3932_, v_levelParams_3933_, v_type_3934_, v_value_3935_, v_hints_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_);
v_res_3944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3944_, 0, _res.v0);
}
lean_dec(v___y_3942_);
lean_dec_ref(v___y_3941_);
lean_dec(v___y_3940_);
lean_dec_ref(v___y_3939_);
lean_dec(v___y_3938_);
lean_dec_ref(v___y_3937_);
return v_res_3944_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_3945_; 
v___x_3945_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3945_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_3946_; lean_object* v___x_3947_; 
v___x_3946_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0);
v___x_3947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3946_);
return v___x_3947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg(){
_start:
{
lean_object* v___x_3949_; 
v___x_3949_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__1);
return v___x_3949_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___boxed(lean_object* v___dummy_3950_){
_start:
{
lean_object* v_res_3951_; 
v_res_3951_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg();
return v_res_3951_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3952_; 
v___x_3952_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg();
return v___x_3952_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2(lean_object* v_00_u03b2_3953_){
_start:
{
lean_object* v___x_3954_; 
v___x_3954_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0);
return v___x_3954_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0(lean_object* v_____r_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_){
_start:
{
lean_object* v___x_3965_; uint8_t v_tag_3966_; 
v___x_3965_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___closed__0));
v_tag_3966_ = 0;
struct lean_results_1 _res = {v___x_3965_, v_tag_3966_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0___boxed(lean_object* v_____r_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_){
_start:
{
lean_object* v_res_3975_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__0(v_____r_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_);
v_res_3975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3975_, 0, _res.v0);
}
lean_dec(v___y_3973_);
lean_dec_ref(v___y_3972_);
lean_dec(v___y_3971_);
lean_dec_ref(v___y_3970_);
lean_dec(v___y_3969_);
lean_dec_ref(v___y_3968_);
return v_res_3975_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3976_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0);
v___x_3977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3977_, 0, v___x_3976_);
return v___x_3977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_3979_; 
v___x_3979_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___closed__0);
return v___x_3979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg();
return v_res_3981_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3983_; lean_object* v___x_3984_; 
v___x_3983_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__0));
v___x_3984_ = l_Lean_stringToMessageData(v___x_3983_);
return v___x_3984_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3986_; lean_object* v___x_3987_; 
v___x_3986_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__2));
v___x_3987_ = l_Lean_stringToMessageData(v___x_3986_);
return v___x_3987_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4(void){
_start:
{
lean_object* v___x_3988_; lean_object* v___x_3989_; 
v___x_3988_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0);
v___x_3989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3988_);
return v___x_3989_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5(void){
_start:
{
lean_object* v___x_3990_; lean_object* v___x_3991_; 
v___x_3990_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4);
v___x_3991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3990_);
lean_ctor_set(v___x_3991_, 1, v___x_3990_);
return v___x_3991_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6(void){
_start:
{
lean_object* v___x_3992_; 
v___x_3992_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1___redArg();
return v___x_3992_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__7(void){
_start:
{
lean_object* v___x_3993_; lean_object* v___x_3994_; 
v___x_3993_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4);
v___x_3994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3993_);
lean_ctor_set(v___x_3994_, 1, v___x_3993_);
return v___x_3994_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__8(void){
_start:
{
lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; 
v___x_3995_ = lean_unsigned_to_nat(0u);
v___x_3996_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4);
v___x_3997_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3997_, 0, v___x_3996_);
lean_ctor_set(v___x_3997_, 1, v___x_3996_);
lean_ctor_set(v___x_3997_, 2, v___x_3995_);
return v___x_3997_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__9(void){
_start:
{
lean_object* v___x_3998_; lean_object* v___x_3999_; 
v___x_3998_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0);
v___x_3999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3999_, 0, v___x_3998_);
lean_ctor_set(v___x_3999_, 1, v___x_3998_);
return v___x_3999_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10(void){
_start:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4000_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___closed__0);
v___x_4001_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__9, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__9_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__9);
v___x_4002_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__8, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__8_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__8);
v___x_4003_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__7, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__7_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__7);
v___x_4004_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__4);
v___x_4005_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6);
v___x_4006_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4006_, 0, v___x_4005_);
lean_ctor_set(v___x_4006_, 1, v___x_4004_);
lean_ctor_set(v___x_4006_, 2, v___x_4003_);
lean_ctor_set(v___x_4006_, 3, v___x_4004_);
lean_ctor_set(v___x_4006_, 4, v___x_4004_);
lean_ctor_set(v___x_4006_, 5, v___x_4004_);
lean_ctor_set(v___x_4006_, 6, v___x_4002_);
lean_ctor_set(v___x_4006_, 7, v___x_4001_);
lean_ctor_set(v___x_4006_, 8, v___x_4000_);
return v___x_4006_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__12(void){
_start:
{
lean_object* v___x_4008_; lean_object* v___x_4009_; 
v___x_4008_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__11));
v___x_4009_ = l_Lean_stringToMessageData(v___x_4008_);
return v___x_4009_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1(lean_object* v___x_4010_, lean_object* v___x_4011_, lean_object* v_inductiveTypeName_4012_, uint8_t v___x_4013_, lean_object* v___x_4014_, lean_object* v___f_4015_, lean_object* v_ctorName_4016_, uint8_t v_addHypotheses_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
lean_object* v___y_4026_; lean_object* v___y_4029_; uint8_t v___y_4030_; 
lean_inc(v_inductiveTypeName_4012_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkContext(v___x_4010_, v___x_4011_, v_inductiveTypeName_4012_, v___x_4013_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
v___y_4029_ = _res.v0;
v___y_4030_ = _res.v1;
}
if (v___y_4030_ == 0)
{
lean_object* v_toCold_4031_; lean_object* v_options_4032_; lean_object* v_currNamespace_4033_; lean_object* v_inheritedTraceOptions_4034_; lean_object* v_instName_4035_; lean_object* v_auxFunNames_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___y_4041_; lean_object* v___y_4042_; lean_object* v___y_4043_; lean_object* v___y_4044_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4047_; lean_object* v___y_4048_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; uint8_t v___y_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4075_; lean_object* v___y_4076_; uint8_t v___y_4077_; lean_object* v___y_4098_; uint8_t v___y_4099_; lean_object* v___y_4100_; lean_object* v___y_4101_; lean_object* v___y_4102_; lean_object* v___y_4103_; lean_object* v___y_4104_; lean_object* v___y_4105_; lean_object* v___y_4114_; uint8_t v___y_4115_; 
v_toCold_4031_ = lean_ctor_get(v___y_4022_, 0);
v_options_4032_ = lean_ctor_get(v_toCold_4031_, 2);
v_currNamespace_4033_ = lean_ctor_get(v_toCold_4031_, 4);
v_inheritedTraceOptions_4034_ = lean_ctor_get(v_toCold_4031_, 11);
v_instName_4035_ = lean_ctor_get(v___y_4029_, 0);
lean_inc(v_instName_4035_);
v_auxFunNames_4036_ = lean_ctor_get(v___y_4029_, 2);
lean_inc_ref(v_auxFunNames_4036_);
lean_dec(v___y_4029_);
v___x_4037_ = lean_unsigned_to_nat(0u);
v___x_4038_ = lean_array_get(v___x_4014_, v_auxFunNames_4036_, v___x_4037_);
lean_dec_ref(v_auxFunNames_4036_);
lean_inc(v_currNamespace_4033_);
v___x_4039_ = l_Lean_Name_append(v_currNamespace_4033_, v___x_4038_);
lean_inc(v_inductiveTypeName_4012_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1(v_inductiveTypeName_4012_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
v___y_4114_ = _res.v0;
v___y_4115_ = _res.v1;
}
if (v___y_4115_ == 0)
{
lean_object* v_a_4117_; lean_object* v___y_4178_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___y_4190_; uint8_t v___y_4191_; 
v___x_4188_ = lean_box(v_addHypotheses_4017_);
lean_inc(v___y_4114_);
lean_inc(v_inductiveTypeName_4012_);
v___x_4189_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkDefaultValue___boxed), 11, 4);
lean_closure_set(v___x_4189_, 0, v_inductiveTypeName_4012_);
lean_closure_set(v___x_4189_, 1, v_ctorName_4016_);
lean_closure_set(v___x_4189_, 2, v___x_4188_);
lean_closure_set(v___x_4189_, 3, v___y_4114_);
lean_inc(v___x_4039_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withDeclName___redArg(v___x_4039_, v___x_4189_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
v___y_4190_ = _res.v0;
v___y_4191_ = _res.v1;
}
if (v___y_4191_ == 0)
{
lean_dec_ref(v___f_4015_);
v_a_4117_ = v___y_4190_;
goto v___jp_4116_;
}
else
{
uint8_t v___x_4192_; 
v___x_4192_ = l_Lean_Exception_isInterrupt(v___y_4190_);
if (v___x_4192_ == 0)
{
uint8_t v___x_4193_; 
lean_inc(v___y_4190_);
v___x_4193_ = l_Lean_Exception_isRuntime(v___y_4190_);
if (v___x_4193_ == 0)
{
uint8_t v_hasTrace_4194_; 
v_hasTrace_4194_ = lean_ctor_get_uint8(v_options_4032_, sizeof(void*)*1);
if (v_hasTrace_4194_ == 0)
{
lean_dec(v___y_4190_);
goto v___jp_4185_;
}
else
{
lean_object* v___x_4195_; lean_object* v___x_4196_; uint8_t v___x_4197_; 
v___x_4195_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_4196_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_4197_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4034_, v_options_4032_, v___x_4196_);
if (v___x_4197_ == 0)
{
lean_dec(v___y_4190_);
goto v___jp_4185_;
}
else
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___y_4201_; uint8_t v___y_4202_; 
v___x_4198_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__12, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__12_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__12);
v___x_4199_ = l_Lean_Exception_toMessageData(v___y_4190_);
lean_dec(v___y_4190_);
v___x_4200_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4200_, 0, v___x_4198_);
lean_ctor_set(v___x_4200_, 1, v___x_4199_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___x_4195_, v___x_4200_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
v___y_4201_ = _res.v0;
v___y_4202_ = _res.v1;
}
if (v___y_4202_ == 0)
{
lean_object* v___x_4203_; 
lean_inc(v___y_4023_);
lean_inc_ref(v___y_4022_);
lean_inc(v___y_4021_);
lean_inc_ref(v___y_4020_);
lean_inc(v___y_4019_);
lean_inc_ref(v___y_4018_);
v___x_4203_ = lean_apply_8(v___f_4015_, v___y_4201_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_, lean_box(0));
v___y_4178_ = v___x_4203_;
goto v___jp_4177_;
}
else
{
uint8_t v_tag_4204_; 
lean_dec(v___y_4114_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec_ref(v___f_4015_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4204_ = 1;
struct lean_results_1 _res = {v___y_4201_, v_tag_4204_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4205_; 
lean_dec(v___y_4114_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec_ref(v___f_4015_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4205_ = 1;
struct lean_results_1 _res = {v___y_4190_, v_tag_4205_};
return _res;
}
}
else
{
uint8_t v_tag_4206_; 
lean_dec(v___y_4114_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec_ref(v___f_4015_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4206_ = 1;
struct lean_results_1 _res = {v___y_4190_, v_tag_4206_};
return _res;
}
}
v___jp_4116_:
{
lean_object* v_snd_4118_; lean_object* v_fst_4119_; lean_object* v_fst_4120_; lean_object* v_snd_4121_; lean_object* v___x_4122_; lean_object* v_toConstantVal_4123_; lean_object* v_env_4124_; lean_object* v_levelParams_4125_; uint32_t v___x_4126_; uint32_t v___x_4127_; uint32_t v___x_4128_; lean_object* v___x_4129_; lean_object* v___y_4130_; uint8_t v___y_4131_; lean_object* v___x_4132_; uint8_t v___x_4133_; lean_object* v___y_4134_; uint8_t v___y_4135_; 
v_snd_4118_ = lean_ctor_get(v_a_4117_, 1);
lean_inc(v_snd_4118_);
v_fst_4119_ = lean_ctor_get(v_a_4117_, 0);
lean_inc(v_fst_4119_);
lean_dec_ref(v_a_4117_);
v_fst_4120_ = lean_ctor_get(v_snd_4118_, 0);
lean_inc_n(v_fst_4120_, 2);
v_snd_4121_ = lean_ctor_get(v_snd_4118_, 1);
lean_inc(v_snd_4121_);
lean_dec(v_snd_4118_);
v___x_4122_ = lean_st_ref_get(v___y_4023_);
v_toConstantVal_4123_ = lean_ctor_get(v___y_4114_, 0);
lean_inc_ref(v_toConstantVal_4123_);
lean_dec(v___y_4114_);
v_env_4124_ = lean_ctor_get(v___x_4122_, 0);
lean_inc_ref(v_env_4124_);
lean_dec(v___x_4122_);
v_levelParams_4125_ = lean_ctor_get(v_toConstantVal_4123_, 1);
lean_inc(v_levelParams_4125_);
lean_dec_ref(v_toConstantVal_4123_);
v___x_4126_ = l_Lean_getMaxHeight(v_env_4124_, v_fst_4120_);
v___x_4127_ = 1;
v___x_4128_ = lean_uint32_add(v___x_4126_, v___x_4127_);
v___x_4129_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_4129_, 0, v___x_4128_);
lean_inc(v___x_4039_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__0___redArg(v___x_4039_, v_levelParams_4125_, v_fst_4119_, v_fst_4120_, v___x_4129_, v___y_4023_);
v___y_4130_ = _res.v0;
v___y_4131_ = _res.v1;
}
v___x_4132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4132_, 0, v___y_4130_);
v___x_4133_ = 0;
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_4132_, v___x_4133_, v___y_4022_, v___y_4023_);
v___y_4134_ = _res.v0;
v___y_4135_ = _res.v1;
}
if (v___y_4135_ == 0)
{
lean_object* v___x_4136_; lean_object* v_env_4137_; lean_object* v___x_4138_; uint8_t v___x_4139_; 
lean_dec(v___y_4134_);
v___x_4136_ = lean_st_ref_get(v___y_4023_);
v_env_4137_ = lean_ctor_get(v___x_4136_, 0);
lean_inc_ref(v_env_4137_);
lean_dec(v___x_4136_);
v___x_4138_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4137_, v_inductiveTypeName_4012_);
lean_inc(v_inductiveTypeName_4012_);
v___x_4139_ = l_Lean_isMarkedMeta(v_env_4137_, v_inductiveTypeName_4012_, v___x_4138_);
lean_dec(v___x_4138_);
lean_dec_ref(v_env_4137_);
if (v___x_4139_ == 0)
{
v___y_4098_ = v_snd_4121_;
v___y_4099_ = v___x_4133_;
v___y_4100_ = v___y_4018_;
v___y_4101_ = v___y_4019_;
v___y_4102_ = v___y_4020_;
v___y_4103_ = v___y_4021_;
v___y_4104_ = v___y_4022_;
v___y_4105_ = v___y_4023_;
goto v___jp_4097_;
}
else
{
lean_object* v___x_4140_; lean_object* v_env_4141_; lean_object* v_nextMacroScope_4142_; lean_object* v_ngen_4143_; lean_object* v_auxDeclNGen_4144_; lean_object* v_traceState_4145_; lean_object* v_recordedDeps_4146_; lean_object* v_messages_4147_; lean_object* v_infoState_4148_; lean_object* v_snapshotTasks_4149_; lean_object* v___x_4151_; uint8_t v_isShared_4152_; uint8_t v_isSharedCheck_4174_; 
v___x_4140_ = lean_st_ref_take(v___y_4023_);
v_env_4141_ = lean_ctor_get(v___x_4140_, 0);
v_nextMacroScope_4142_ = lean_ctor_get(v___x_4140_, 1);
v_ngen_4143_ = lean_ctor_get(v___x_4140_, 2);
v_auxDeclNGen_4144_ = lean_ctor_get(v___x_4140_, 3);
v_traceState_4145_ = lean_ctor_get(v___x_4140_, 4);
v_recordedDeps_4146_ = lean_ctor_get(v___x_4140_, 6);
v_messages_4147_ = lean_ctor_get(v___x_4140_, 7);
v_infoState_4148_ = lean_ctor_get(v___x_4140_, 8);
v_snapshotTasks_4149_ = lean_ctor_get(v___x_4140_, 9);
v_isSharedCheck_4174_ = !lean_is_exclusive(v___x_4140_);
if (v_isSharedCheck_4174_ == 0)
{
lean_object* v_unused_4175_; 
v_unused_4175_ = lean_ctor_get(v___x_4140_, 5);
lean_dec(v_unused_4175_);
v___x_4151_ = v___x_4140_;
v_isShared_4152_ = v_isSharedCheck_4174_;
goto v_resetjp_4150_;
}
else
{
lean_inc(v_snapshotTasks_4149_);
lean_inc(v_infoState_4148_);
lean_inc(v_messages_4147_);
lean_inc(v_recordedDeps_4146_);
lean_inc(v_traceState_4145_);
lean_inc(v_auxDeclNGen_4144_);
lean_inc(v_ngen_4143_);
lean_inc(v_nextMacroScope_4142_);
lean_inc(v_env_4141_);
lean_dec(v___x_4140_);
v___x_4151_ = lean_box(0);
v_isShared_4152_ = v_isSharedCheck_4174_;
goto v_resetjp_4150_;
}
v_resetjp_4150_:
{
lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4156_; 
lean_inc(v___x_4039_);
v___x_4153_ = l_Lean_markMeta(v_env_4141_, v___x_4039_);
v___x_4154_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5);
if (v_isShared_4152_ == 0)
{
lean_ctor_set(v___x_4151_, 5, v___x_4154_);
lean_ctor_set(v___x_4151_, 0, v___x_4153_);
v___x_4156_ = v___x_4151_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v___x_4153_);
lean_ctor_set(v_reuseFailAlloc_4173_, 1, v_nextMacroScope_4142_);
lean_ctor_set(v_reuseFailAlloc_4173_, 2, v_ngen_4143_);
lean_ctor_set(v_reuseFailAlloc_4173_, 3, v_auxDeclNGen_4144_);
lean_ctor_set(v_reuseFailAlloc_4173_, 4, v_traceState_4145_);
lean_ctor_set(v_reuseFailAlloc_4173_, 5, v___x_4154_);
lean_ctor_set(v_reuseFailAlloc_4173_, 6, v_recordedDeps_4146_);
lean_ctor_set(v_reuseFailAlloc_4173_, 7, v_messages_4147_);
lean_ctor_set(v_reuseFailAlloc_4173_, 8, v_infoState_4148_);
lean_ctor_set(v_reuseFailAlloc_4173_, 9, v_snapshotTasks_4149_);
v___x_4156_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v_mctx_4159_; lean_object* v_zetaDeltaFVarIds_4160_; lean_object* v_postponed_4161_; lean_object* v_diag_4162_; lean_object* v___x_4164_; uint8_t v_isShared_4165_; uint8_t v_isSharedCheck_4171_; 
v___x_4157_ = lean_st_ref_put(v___y_4023_, v___x_4156_);
v___x_4158_ = lean_st_ref_take(v___y_4021_);
v_mctx_4159_ = lean_ctor_get(v___x_4158_, 0);
v_zetaDeltaFVarIds_4160_ = lean_ctor_get(v___x_4158_, 2);
v_postponed_4161_ = lean_ctor_get(v___x_4158_, 3);
v_diag_4162_ = lean_ctor_get(v___x_4158_, 4);
v_isSharedCheck_4171_ = !lean_is_exclusive(v___x_4158_);
if (v_isSharedCheck_4171_ == 0)
{
lean_object* v_unused_4172_; 
v_unused_4172_ = lean_ctor_get(v___x_4158_, 1);
lean_dec(v_unused_4172_);
v___x_4164_ = v___x_4158_;
v_isShared_4165_ = v_isSharedCheck_4171_;
goto v_resetjp_4163_;
}
else
{
lean_inc(v_diag_4162_);
lean_inc(v_postponed_4161_);
lean_inc(v_zetaDeltaFVarIds_4160_);
lean_inc(v_mctx_4159_);
lean_dec(v___x_4158_);
v___x_4164_ = lean_box(0);
v_isShared_4165_ = v_isSharedCheck_4171_;
goto v_resetjp_4163_;
}
v_resetjp_4163_:
{
lean_object* v___x_4166_; lean_object* v___x_4168_; 
v___x_4166_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10);
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 1, v___x_4166_);
v___x_4168_ = v___x_4164_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4170_; 
v_reuseFailAlloc_4170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4170_, 0, v_mctx_4159_);
lean_ctor_set(v_reuseFailAlloc_4170_, 1, v___x_4166_);
lean_ctor_set(v_reuseFailAlloc_4170_, 2, v_zetaDeltaFVarIds_4160_);
lean_ctor_set(v_reuseFailAlloc_4170_, 3, v_postponed_4161_);
lean_ctor_set(v_reuseFailAlloc_4170_, 4, v_diag_4162_);
v___x_4168_ = v_reuseFailAlloc_4170_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
lean_object* v___x_4169_; 
v___x_4169_ = lean_st_ref_put(v___y_4021_, v___x_4168_);
v___y_4098_ = v_snd_4121_;
v___y_4099_ = v___x_4133_;
v___y_4100_ = v___y_4018_;
v___y_4101_ = v___y_4019_;
v___y_4102_ = v___y_4020_;
v___y_4103_ = v___y_4021_;
v___y_4104_ = v___y_4022_;
v___y_4105_ = v___y_4023_;
goto v___jp_4097_;
}
}
}
}
}
}
else
{
uint8_t v_tag_4176_; 
lean_dec(v_snd_4121_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4176_ = 1;
struct lean_results_1 _res = {v___y_4134_, v_tag_4176_};
return _res;
}
}
v___jp_4177_:
{
if (lean_ptr_tag(v___y_4178_) == 0)
{
lean_object* v_a_4179_; 
v_a_4179_ = lean_ctor_get(v___y_4178_, 0);
lean_inc(v_a_4179_);
lean_dec_ref_known(v___y_4178_, 1);
if (lean_obj_tag(v_a_4179_) == 0)
{
lean_object* v_a_4180_; uint8_t v_tag_4181_; 
lean_dec(v___y_4114_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v_inductiveTypeName_4012_);
v_a_4180_ = lean_ctor_get(v_a_4179_, 0);
lean_inc(v_a_4180_);
lean_dec_ref_known(v_a_4179_, 1);
v_tag_4181_ = 0;
struct lean_results_1 _res = {v_a_4180_, v_tag_4181_};
return _res;
}
else
{
lean_object* v_a_4182_; 
v_a_4182_ = lean_ctor_get(v_a_4179_, 0);
lean_inc(v_a_4182_);
lean_dec_ref_known(v_a_4179_, 1);
v_a_4117_ = v_a_4182_;
goto v___jp_4116_;
}
}
else
{
lean_object* v_a_4183_; uint8_t v_tag_4184_; 
lean_dec(v___y_4114_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v_inductiveTypeName_4012_);
v_a_4183_ = lean_ctor_get(v___y_4178_, 0);
lean_inc(v_a_4183_);
lean_dec_ref_known(v___y_4178_, 1);
v_tag_4184_ = 1;
struct lean_results_1 _res = {v_a_4183_, v_tag_4184_};
return _res;
}
}
v___jp_4185_:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; 
v___x_4186_ = lean_box(0);
lean_inc(v___y_4023_);
lean_inc_ref(v___y_4022_);
lean_inc(v___y_4021_);
lean_inc_ref(v___y_4020_);
lean_inc(v___y_4019_);
lean_inc_ref(v___y_4018_);
v___x_4187_ = lean_apply_8(v___f_4015_, v___x_4186_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_, lean_box(0));
v___y_4178_ = v___x_4187_;
goto v___jp_4177_;
}
}
else
{
uint8_t v_tag_4207_; 
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v_ctorName_4016_);
lean_dec_ref(v___f_4015_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4207_ = 1;
struct lean_results_1 _res = {v___y_4114_, v_tag_4207_};
return _res;
}
v___jp_4040_:
{
lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___y_4051_; uint8_t v___y_4052_; 
v___x_4049_ = l_Lean_mkIdent(v_instName_4035_);
v___x_4050_ = l_Lean_mkCIdent(v___x_4039_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith(v_inductiveTypeName_4012_, v___x_4049_, v___y_4042_, v___x_4050_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_);
v___y_4051_ = _res.v0;
v___y_4052_ = _res.v1;
}
lean_dec(v___y_4044_);
lean_dec_ref(v___y_4043_);
lean_dec(v___y_4042_);
if (v___y_4052_ == 0)
{
lean_object* v_toCold_4053_; lean_object* v_options_4054_; uint8_t v_hasTrace_4055_; 
v_toCold_4053_ = lean_ctor_get(v___y_4047_, 0);
v_options_4054_ = lean_ctor_get(v_toCold_4053_, 2);
v_hasTrace_4055_ = lean_ctor_get_uint8(v_options_4054_, sizeof(void*)*1);
if (v_hasTrace_4055_ == 0)
{
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
lean_dec(v___y_4041_);
v___y_4026_ = v___y_4051_;
goto v___jp_4025_;
}
else
{
lean_object* v_inheritedTraceOptions_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; uint8_t v___x_4059_; 
v_inheritedTraceOptions_4056_ = lean_ctor_get(v_toCold_4053_, 11);
v___x_4057_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__5));
lean_inc(v___y_4041_);
v___x_4058_ = l_Lean_Name_append(v___x_4057_, v___y_4041_);
v___x_4059_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4056_, v_options_4054_, v___x_4058_);
lean_dec(v___x_4058_);
if (v___x_4059_ == 0)
{
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
lean_dec(v___y_4041_);
v___y_4026_ = v___y_4051_;
goto v___jp_4025_;
}
else
{
lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___y_4063_; uint8_t v___y_4064_; 
v___x_4060_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__1, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__1_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__1);
lean_inc(v___y_4051_);
v___x_4061_ = l_Lean_MessageData_ofSyntax(v___y_4051_);
v___x_4062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4062_, 0, v___x_4060_);
lean_ctor_set(v___x_4062_, 1, v___x_4061_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___y_4041_, v___x_4062_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_);
v___y_4063_ = _res.v0;
v___y_4064_ = _res.v1;
}
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
if (v___y_4064_ == 0)
{
lean_dec(v___y_4063_);
v___y_4026_ = v___y_4051_;
goto v___jp_4025_;
}
else
{
uint8_t v_tag_4065_; 
lean_dec(v___y_4051_);
v_tag_4065_ = 1;
struct lean_results_1 _res = {v___y_4063_, v_tag_4065_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4066_; 
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
lean_dec(v___y_4041_);
v_tag_4066_ = 1;
struct lean_results_1 _res = {v___y_4051_, v_tag_4066_};
return _res;
}
}
v___jp_4067_:
{
lean_object* v___y_4078_; uint8_t v___y_4079_; 
{
struct lean_results_1 _res = l_Lean_compileDecls(v___y_4074_, v___y_4077_, v___y_4070_, v___y_4069_);
v___y_4078_ = _res.v0;
v___y_4079_ = _res.v1;
}
if (v___y_4079_ == 0)
{
lean_object* v___y_4080_; uint8_t v___y_4081_; 
lean_dec(v___y_4078_);
lean_inc(v___x_4039_);
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___x_4039_, v___y_4070_, v___y_4069_);
v___y_4080_ = _res.v0;
v___y_4081_ = _res.v1;
}
if (v___y_4081_ == 0)
{
lean_object* v_toCold_4082_; lean_object* v_options_4083_; lean_object* v_inheritedTraceOptions_4084_; uint8_t v_hasTrace_4085_; lean_object* v___x_4086_; 
lean_dec(v___y_4080_);
v_toCold_4082_ = lean_ctor_get(v___y_4070_, 0);
v_options_4083_ = lean_ctor_get(v_toCold_4082_, 2);
v_inheritedTraceOptions_4084_ = lean_ctor_get(v_toCold_4082_, 11);
v_hasTrace_4085_ = lean_ctor_get_uint8(v_options_4083_, sizeof(void*)*1);
v___x_4086_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
if (v_hasTrace_4085_ == 0)
{
v___y_4041_ = v___x_4086_;
v___y_4042_ = v___y_4068_;
v___y_4043_ = v___y_4072_;
v___y_4044_ = v___y_4076_;
v___y_4045_ = v___y_4073_;
v___y_4046_ = v___y_4075_;
v___y_4047_ = v___y_4070_;
v___y_4048_ = v___y_4069_;
goto v___jp_4040_;
}
else
{
lean_object* v___x_4087_; uint8_t v___x_4088_; 
v___x_4087_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__6);
v___x_4088_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4084_, v_options_4083_, v___x_4087_);
if (v___x_4088_ == 0)
{
v___y_4041_ = v___x_4086_;
v___y_4042_ = v___y_4068_;
v___y_4043_ = v___y_4072_;
v___y_4044_ = v___y_4076_;
v___y_4045_ = v___y_4073_;
v___y_4046_ = v___y_4075_;
v___y_4047_ = v___y_4070_;
v___y_4048_ = v___y_4069_;
goto v___jp_4040_;
}
else
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___y_4092_; uint8_t v___y_4093_; 
v___x_4089_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__3, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__3_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__3);
lean_inc(v___x_4039_);
v___x_4090_ = l_Lean_MessageData_ofConstName(v___x_4039_, v___y_4071_);
v___x_4091_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4089_);
lean_ctor_set(v___x_4091_, 1, v___x_4090_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux_spec__0___redArg(v___x_4086_, v___x_4091_, v___y_4073_, v___y_4075_, v___y_4070_, v___y_4069_);
v___y_4092_ = _res.v0;
v___y_4093_ = _res.v1;
}
if (v___y_4093_ == 0)
{
lean_dec(v___y_4092_);
v___y_4041_ = v___x_4086_;
v___y_4042_ = v___y_4068_;
v___y_4043_ = v___y_4072_;
v___y_4044_ = v___y_4076_;
v___y_4045_ = v___y_4073_;
v___y_4046_ = v___y_4075_;
v___y_4047_ = v___y_4070_;
v___y_4048_ = v___y_4069_;
goto v___jp_4040_;
}
else
{
uint8_t v_tag_4094_; 
lean_dec(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4073_);
lean_dec_ref(v___y_4072_);
lean_dec_ref(v___y_4070_);
lean_dec(v___y_4069_);
lean_dec(v___y_4068_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4094_ = 1;
struct lean_results_1 _res = {v___y_4092_, v_tag_4094_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4095_; 
lean_dec(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4073_);
lean_dec_ref(v___y_4072_);
lean_dec_ref(v___y_4070_);
lean_dec(v___y_4069_);
lean_dec(v___y_4068_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4095_ = 1;
struct lean_results_1 _res = {v___y_4080_, v_tag_4095_};
return _res;
}
}
else
{
uint8_t v_tag_4096_; 
lean_dec(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4073_);
lean_dec_ref(v___y_4072_);
lean_dec_ref(v___y_4070_);
lean_dec(v___y_4069_);
lean_dec(v___y_4068_);
lean_dec(v___x_4039_);
lean_dec(v_instName_4035_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4096_ = 1;
struct lean_results_1 _res = {v___y_4078_, v_tag_4096_};
return _res;
}
}
v___jp_4097_:
{
lean_object* v___x_4106_; lean_object* v_env_4107_; uint8_t v_isNoncomputableSection_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; 
v___x_4106_ = lean_st_ref_get(v___y_4105_);
v_env_4107_ = lean_ctor_get(v___x_4106_, 0);
lean_inc_ref(v_env_4107_);
lean_dec(v___x_4106_);
v_isNoncomputableSection_4108_ = lean_ctor_get_uint8(v___y_4100_, sizeof(void*)*8 + 4);
v___x_4109_ = lean_unsigned_to_nat(1u);
v___x_4110_ = lean_mk_empty_array_with_capacity(v___x_4109_);
lean_inc(v___x_4039_);
v___x_4111_ = lean_array_push(v___x_4110_, v___x_4039_);
if (v_isNoncomputableSection_4108_ == 0)
{
lean_dec_ref(v_env_4107_);
v___y_4068_ = v___y_4098_;
v___y_4069_ = v___y_4105_;
v___y_4070_ = v___y_4104_;
v___y_4071_ = v___y_4099_;
v___y_4072_ = v___y_4100_;
v___y_4073_ = v___y_4102_;
v___y_4074_ = v___x_4111_;
v___y_4075_ = v___y_4103_;
v___y_4076_ = v___y_4101_;
v___y_4077_ = v___x_4013_;
goto v___jp_4067_;
}
else
{
lean_object* v___x_4112_; uint8_t v___x_4113_; 
v___x_4112_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4107_, v___x_4039_);
lean_inc(v___x_4039_);
v___x_4113_ = l_Lean_isMarkedMeta(v_env_4107_, v___x_4039_, v___x_4112_);
lean_dec(v___x_4112_);
lean_dec_ref(v_env_4107_);
v___y_4068_ = v___y_4098_;
v___y_4069_ = v___y_4105_;
v___y_4070_ = v___y_4104_;
v___y_4071_ = v___y_4099_;
v___y_4072_ = v___y_4100_;
v___y_4073_ = v___y_4102_;
v___y_4074_ = v___x_4111_;
v___y_4075_ = v___y_4103_;
v___y_4076_ = v___y_4101_;
v___y_4077_ = v___x_4113_;
goto v___jp_4067_;
}
}
}
else
{
uint8_t v_tag_4208_; 
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v_ctorName_4016_);
lean_dec_ref(v___f_4015_);
lean_dec(v_inductiveTypeName_4012_);
v_tag_4208_ = 1;
struct lean_results_1 _res = {v___y_4029_, v_tag_4208_};
return _res;
}
v___jp_4025_:
{
lean_object* v___x_4027_; uint8_t v_tag_4028_; 
v___x_4027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4027_, 0, v___y_4026_);
v_tag_4028_ = 0;
struct lean_results_1 _res = {v___x_4027_, v_tag_4028_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___boxed(lean_object* v___x_4209_, lean_object* v___x_4210_, lean_object* v_inductiveTypeName_4211_, lean_object* v___x_4212_, lean_object* v___x_4213_, lean_object* v___f_4214_, lean_object* v_ctorName_4215_, lean_object* v_addHypotheses_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_){
_start:
{
uint8_t v___x_16540__boxed_4224_; uint8_t v_addHypotheses_boxed_4225_; lean_object* v_res_4226_; 
v___x_16540__boxed_4224_ = lean_unbox(v___x_4212_);
v_addHypotheses_boxed_4225_ = lean_unbox(v_addHypotheses_4216_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1(v___x_4209_, v___x_4210_, v_inductiveTypeName_4211_, v___x_16540__boxed_4224_, v___x_4213_, v___f_4214_, v_ctorName_4215_, v_addHypotheses_boxed_4225_, v___y_4217_, v___y_4218_, v___y_4219_, v___y_4220_, v___y_4221_, v___y_4222_);
v_res_4226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4226_, 0, _res.v0);
}
lean_dec(v___x_4213_);
return v_res_4226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0(lean_object* v___y_4227_, uint8_t v_isExporting_4228_, lean_object* v___x_4229_, lean_object* v___y_4230_, lean_object* v___x_4231_, lean_object* v_a_x3f_4232_){
_start:
{
lean_object* v___x_4234_; lean_object* v_env_4235_; lean_object* v_nextMacroScope_4236_; lean_object* v_ngen_4237_; lean_object* v_auxDeclNGen_4238_; lean_object* v_traceState_4239_; lean_object* v_recordedDeps_4240_; lean_object* v_messages_4241_; lean_object* v_infoState_4242_; lean_object* v_snapshotTasks_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4268_; 
v___x_4234_ = lean_st_ref_take(v___y_4227_);
v_env_4235_ = lean_ctor_get(v___x_4234_, 0);
v_nextMacroScope_4236_ = lean_ctor_get(v___x_4234_, 1);
v_ngen_4237_ = lean_ctor_get(v___x_4234_, 2);
v_auxDeclNGen_4238_ = lean_ctor_get(v___x_4234_, 3);
v_traceState_4239_ = lean_ctor_get(v___x_4234_, 4);
v_recordedDeps_4240_ = lean_ctor_get(v___x_4234_, 6);
v_messages_4241_ = lean_ctor_get(v___x_4234_, 7);
v_infoState_4242_ = lean_ctor_get(v___x_4234_, 8);
v_snapshotTasks_4243_ = lean_ctor_get(v___x_4234_, 9);
v_isSharedCheck_4268_ = !lean_is_exclusive(v___x_4234_);
if (v_isSharedCheck_4268_ == 0)
{
lean_object* v_unused_4269_; 
v_unused_4269_ = lean_ctor_get(v___x_4234_, 5);
lean_dec(v_unused_4269_);
v___x_4245_ = v___x_4234_;
v_isShared_4246_ = v_isSharedCheck_4268_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_snapshotTasks_4243_);
lean_inc(v_infoState_4242_);
lean_inc(v_messages_4241_);
lean_inc(v_recordedDeps_4240_);
lean_inc(v_traceState_4239_);
lean_inc(v_auxDeclNGen_4238_);
lean_inc(v_ngen_4237_);
lean_inc(v_nextMacroScope_4236_);
lean_inc(v_env_4235_);
lean_dec(v___x_4234_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4268_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
lean_object* v___x_4247_; lean_object* v___x_4249_; 
v___x_4247_ = l_Lean_Environment_setExporting(v_env_4235_, v_isExporting_4228_);
if (v_isShared_4246_ == 0)
{
lean_ctor_set(v___x_4245_, 5, v___x_4229_);
lean_ctor_set(v___x_4245_, 0, v___x_4247_);
v___x_4249_ = v___x_4245_;
goto v_reusejp_4248_;
}
else
{
lean_object* v_reuseFailAlloc_4267_; 
v_reuseFailAlloc_4267_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4267_, 0, v___x_4247_);
lean_ctor_set(v_reuseFailAlloc_4267_, 1, v_nextMacroScope_4236_);
lean_ctor_set(v_reuseFailAlloc_4267_, 2, v_ngen_4237_);
lean_ctor_set(v_reuseFailAlloc_4267_, 3, v_auxDeclNGen_4238_);
lean_ctor_set(v_reuseFailAlloc_4267_, 4, v_traceState_4239_);
lean_ctor_set(v_reuseFailAlloc_4267_, 5, v___x_4229_);
lean_ctor_set(v_reuseFailAlloc_4267_, 6, v_recordedDeps_4240_);
lean_ctor_set(v_reuseFailAlloc_4267_, 7, v_messages_4241_);
lean_ctor_set(v_reuseFailAlloc_4267_, 8, v_infoState_4242_);
lean_ctor_set(v_reuseFailAlloc_4267_, 9, v_snapshotTasks_4243_);
v___x_4249_ = v_reuseFailAlloc_4267_;
goto v_reusejp_4248_;
}
v_reusejp_4248_:
{
lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v_mctx_4252_; lean_object* v_zetaDeltaFVarIds_4253_; lean_object* v_postponed_4254_; lean_object* v_diag_4255_; lean_object* v___x_4257_; uint8_t v_isShared_4258_; uint8_t v_isSharedCheck_4265_; 
v___x_4250_ = lean_st_ref_put(v___y_4227_, v___x_4249_);
v___x_4251_ = lean_st_ref_take(v___y_4230_);
v_mctx_4252_ = lean_ctor_get(v___x_4251_, 0);
v_zetaDeltaFVarIds_4253_ = lean_ctor_get(v___x_4251_, 2);
v_postponed_4254_ = lean_ctor_get(v___x_4251_, 3);
v_diag_4255_ = lean_ctor_get(v___x_4251_, 4);
v_isSharedCheck_4265_ = !lean_is_exclusive(v___x_4251_);
if (v_isSharedCheck_4265_ == 0)
{
lean_object* v_unused_4266_; 
v_unused_4266_ = lean_ctor_get(v___x_4251_, 1);
lean_dec(v_unused_4266_);
v___x_4257_ = v___x_4251_;
v_isShared_4258_ = v_isSharedCheck_4265_;
goto v_resetjp_4256_;
}
else
{
lean_inc(v_diag_4255_);
lean_inc(v_postponed_4254_);
lean_inc(v_zetaDeltaFVarIds_4253_);
lean_inc(v_mctx_4252_);
lean_dec(v___x_4251_);
v___x_4257_ = lean_box(0);
v_isShared_4258_ = v_isSharedCheck_4265_;
goto v_resetjp_4256_;
}
v_resetjp_4256_:
{
lean_object* v___x_4259_; lean_object* v___x_4261_; 
v___x_4259_ = lean_box(0);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 1, v___x_4231_);
v___x_4261_ = v___x_4257_;
goto v_reusejp_4260_;
}
else
{
lean_object* v_reuseFailAlloc_4264_; 
v_reuseFailAlloc_4264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4264_, 0, v_mctx_4252_);
lean_ctor_set(v_reuseFailAlloc_4264_, 1, v___x_4231_);
lean_ctor_set(v_reuseFailAlloc_4264_, 2, v_zetaDeltaFVarIds_4253_);
lean_ctor_set(v_reuseFailAlloc_4264_, 3, v_postponed_4254_);
lean_ctor_set(v_reuseFailAlloc_4264_, 4, v_diag_4255_);
v___x_4261_ = v_reuseFailAlloc_4264_;
goto v_reusejp_4260_;
}
v_reusejp_4260_:
{
lean_object* v___x_4262_; uint8_t v_tag_4263_; 
v___x_4262_ = lean_st_ref_put(v___y_4230_, v___x_4261_);
v_tag_4263_ = 0;
struct lean_results_1 _res = {v___x_4259_, v_tag_4263_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0___boxed(lean_object* v___y_4270_, lean_object* v_isExporting_4271_, lean_object* v___x_4272_, lean_object* v___y_4273_, lean_object* v___x_4274_, lean_object* v_a_x3f_4275_, lean_object* v___y_4276_){
_start:
{
uint8_t v_isExporting_boxed_4277_; lean_object* v_res_4278_; 
v_isExporting_boxed_4277_ = lean_unbox(v_isExporting_4271_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0(v___y_4270_, v_isExporting_boxed_4277_, v___x_4272_, v___y_4273_, v___x_4274_, v_a_x3f_4275_);
v_res_4278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4278_, 0, _res.v0);
}
lean_dec(v_a_x3f_4275_);
lean_dec(v___y_4273_);
lean_dec(v___y_4270_);
return v_res_4278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg(lean_object* v_x_4279_, uint8_t v_isExporting_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_){
_start:
{
lean_object* v___x_4288_; lean_object* v_env_4289_; lean_object* v___x_4290_; uint8_t v_isModule_4291_; 
v___x_4288_ = lean_st_ref_get(v___y_4286_);
v_env_4289_ = lean_ctor_get(v___x_4288_, 0);
lean_inc_ref(v_env_4289_);
lean_dec(v___x_4288_);
v___x_4290_ = l_Lean_Environment_header(v_env_4289_);
v_isModule_4291_ = lean_ctor_get_uint8(v___x_4290_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4290_);
if (v_isModule_4291_ == 0)
{
lean_object* v___x_4292_; 
lean_dec_ref(v_env_4289_);
lean_inc(v___y_4286_);
lean_inc_ref(v___y_4285_);
lean_inc(v___y_4284_);
lean_inc_ref(v___y_4283_);
lean_inc(v___y_4282_);
lean_inc_ref(v___y_4281_);
v___x_4292_ = lean_apply_7(v_x_4279_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4292_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4292_);
lean_dec_ref(v___x_4292_);
return _res;
}
else
{
uint8_t v_isExporting_4293_; 
v_isExporting_4293_ = lean_ctor_get_uint8(v_env_4289_, sizeof(void*)*13);
lean_dec_ref(v_env_4289_);
if (v_isExporting_4280_ == 0)
{
if (v_isExporting_4293_ == 0)
{
lean_object* v___x_4348_; 
lean_inc(v___y_4286_);
lean_inc_ref(v___y_4285_);
lean_inc(v___y_4284_);
lean_inc_ref(v___y_4283_);
lean_inc(v___y_4282_);
lean_inc_ref(v___y_4281_);
v___x_4348_ = lean_apply_7(v_x_4279_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4348_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4348_);
lean_dec_ref(v___x_4348_);
return _res;
}
else
{
goto v___jp_4294_;
}
}
else
{
if (v_isExporting_4293_ == 0)
{
goto v___jp_4294_;
}
else
{
lean_object* v___x_4349_; 
lean_inc(v___y_4286_);
lean_inc_ref(v___y_4285_);
lean_inc(v___y_4284_);
lean_inc_ref(v___y_4283_);
lean_inc(v___y_4282_);
lean_inc_ref(v___y_4281_);
v___x_4349_ = lean_apply_7(v_x_4279_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4349_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4349_);
lean_dec_ref(v___x_4349_);
return _res;
}
}
v___jp_4294_:
{
lean_object* v___x_4295_; lean_object* v_env_4296_; lean_object* v_nextMacroScope_4297_; lean_object* v_ngen_4298_; lean_object* v_auxDeclNGen_4299_; lean_object* v_traceState_4300_; lean_object* v_recordedDeps_4301_; lean_object* v_messages_4302_; lean_object* v_infoState_4303_; lean_object* v_snapshotTasks_4304_; lean_object* v___x_4306_; uint8_t v_isShared_4307_; uint8_t v_isSharedCheck_4346_; 
v___x_4295_ = lean_st_ref_take(v___y_4286_);
v_env_4296_ = lean_ctor_get(v___x_4295_, 0);
v_nextMacroScope_4297_ = lean_ctor_get(v___x_4295_, 1);
v_ngen_4298_ = lean_ctor_get(v___x_4295_, 2);
v_auxDeclNGen_4299_ = lean_ctor_get(v___x_4295_, 3);
v_traceState_4300_ = lean_ctor_get(v___x_4295_, 4);
v_recordedDeps_4301_ = lean_ctor_get(v___x_4295_, 6);
v_messages_4302_ = lean_ctor_get(v___x_4295_, 7);
v_infoState_4303_ = lean_ctor_get(v___x_4295_, 8);
v_snapshotTasks_4304_ = lean_ctor_get(v___x_4295_, 9);
v_isSharedCheck_4346_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4346_ == 0)
{
lean_object* v_unused_4347_; 
v_unused_4347_ = lean_ctor_get(v___x_4295_, 5);
lean_dec(v_unused_4347_);
v___x_4306_ = v___x_4295_;
v_isShared_4307_ = v_isSharedCheck_4346_;
goto v_resetjp_4305_;
}
else
{
lean_inc(v_snapshotTasks_4304_);
lean_inc(v_infoState_4303_);
lean_inc(v_messages_4302_);
lean_inc(v_recordedDeps_4301_);
lean_inc(v_traceState_4300_);
lean_inc(v_auxDeclNGen_4299_);
lean_inc(v_ngen_4298_);
lean_inc(v_nextMacroScope_4297_);
lean_inc(v_env_4296_);
lean_dec(v___x_4295_);
v___x_4306_ = lean_box(0);
v_isShared_4307_ = v_isSharedCheck_4346_;
goto v_resetjp_4305_;
}
v_resetjp_4305_:
{
lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4311_; 
v___x_4308_ = l_Lean_Environment_setExporting(v_env_4296_, v_isExporting_4280_);
v___x_4309_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__5);
if (v_isShared_4307_ == 0)
{
lean_ctor_set(v___x_4306_, 5, v___x_4309_);
lean_ctor_set(v___x_4306_, 0, v___x_4308_);
v___x_4311_ = v___x_4306_;
goto v_reusejp_4310_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v___x_4308_);
lean_ctor_set(v_reuseFailAlloc_4345_, 1, v_nextMacroScope_4297_);
lean_ctor_set(v_reuseFailAlloc_4345_, 2, v_ngen_4298_);
lean_ctor_set(v_reuseFailAlloc_4345_, 3, v_auxDeclNGen_4299_);
lean_ctor_set(v_reuseFailAlloc_4345_, 4, v_traceState_4300_);
lean_ctor_set(v_reuseFailAlloc_4345_, 5, v___x_4309_);
lean_ctor_set(v_reuseFailAlloc_4345_, 6, v_recordedDeps_4301_);
lean_ctor_set(v_reuseFailAlloc_4345_, 7, v_messages_4302_);
lean_ctor_set(v_reuseFailAlloc_4345_, 8, v_infoState_4303_);
lean_ctor_set(v_reuseFailAlloc_4345_, 9, v_snapshotTasks_4304_);
v___x_4311_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4310_;
}
v_reusejp_4310_:
{
lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v_mctx_4314_; lean_object* v_zetaDeltaFVarIds_4315_; lean_object* v_postponed_4316_; lean_object* v_diag_4317_; lean_object* v___x_4319_; uint8_t v_isShared_4320_; uint8_t v_isSharedCheck_4343_; 
v___x_4312_ = lean_st_ref_put(v___y_4286_, v___x_4311_);
v___x_4313_ = lean_st_ref_take(v___y_4284_);
v_mctx_4314_ = lean_ctor_get(v___x_4313_, 0);
v_zetaDeltaFVarIds_4315_ = lean_ctor_get(v___x_4313_, 2);
v_postponed_4316_ = lean_ctor_get(v___x_4313_, 3);
v_diag_4317_ = lean_ctor_get(v___x_4313_, 4);
v_isSharedCheck_4343_ = !lean_is_exclusive(v___x_4313_);
if (v_isSharedCheck_4343_ == 0)
{
lean_object* v_unused_4344_; 
v_unused_4344_ = lean_ctor_get(v___x_4313_, 1);
lean_dec(v_unused_4344_);
v___x_4319_ = v___x_4313_;
v_isShared_4320_ = v_isSharedCheck_4343_;
goto v_resetjp_4318_;
}
else
{
lean_inc(v_diag_4317_);
lean_inc(v_postponed_4316_);
lean_inc(v_zetaDeltaFVarIds_4315_);
lean_inc(v_mctx_4314_);
lean_dec(v___x_4313_);
v___x_4319_ = lean_box(0);
v_isShared_4320_ = v_isSharedCheck_4343_;
goto v_resetjp_4318_;
}
v_resetjp_4318_:
{
lean_object* v___x_4321_; lean_object* v___x_4323_; 
v___x_4321_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__10);
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 1, v___x_4321_);
v___x_4323_ = v___x_4319_;
goto v_reusejp_4322_;
}
else
{
lean_object* v_reuseFailAlloc_4342_; 
v_reuseFailAlloc_4342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4342_, 0, v_mctx_4314_);
lean_ctor_set(v_reuseFailAlloc_4342_, 1, v___x_4321_);
lean_ctor_set(v_reuseFailAlloc_4342_, 2, v_zetaDeltaFVarIds_4315_);
lean_ctor_set(v_reuseFailAlloc_4342_, 3, v_postponed_4316_);
lean_ctor_set(v_reuseFailAlloc_4342_, 4, v_diag_4317_);
v___x_4323_ = v_reuseFailAlloc_4342_;
goto v_reusejp_4322_;
}
v_reusejp_4322_:
{
lean_object* v___x_4324_; lean_object* v_r_4325_; 
v___x_4324_ = lean_st_ref_put(v___y_4284_, v___x_4323_);
lean_inc(v___y_4286_);
lean_inc_ref(v___y_4285_);
lean_inc(v___y_4284_);
lean_inc_ref(v___y_4283_);
lean_inc(v___y_4282_);
lean_inc_ref(v___y_4281_);
v_r_4325_ = lean_apply_7(v_x_4279_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_, lean_box(0));
if (lean_ptr_tag(v_r_4325_) == 0)
{
lean_object* v_a_4326_; lean_object* v___x_4328_; uint8_t v_isShared_4329_; uint8_t v_isSharedCheck_4336_; 
v_a_4326_ = lean_ctor_get(v_r_4325_, 0);
v_isSharedCheck_4336_ = !lean_is_exclusive(v_r_4325_);
if (v_isSharedCheck_4336_ == 0)
{
v___x_4328_ = v_r_4325_;
v_isShared_4329_ = v_isSharedCheck_4336_;
goto v_resetjp_4327_;
}
else
{
lean_inc(v_a_4326_);
lean_dec(v_r_4325_);
v___x_4328_ = lean_box(0);
v_isShared_4329_ = v_isSharedCheck_4336_;
goto v_resetjp_4327_;
}
v_resetjp_4327_:
{
lean_object* v___x_4331_; 
lean_inc(v_a_4326_);
if (v_isShared_4329_ == 0)
{
lean_ctor_set_tag(v___x_4328_, 1);
v___x_4331_ = v___x_4328_;
goto v_reusejp_4330_;
}
else
{
lean_object* v_reuseFailAlloc_4335_; 
v_reuseFailAlloc_4335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4335_, 0, v_a_4326_);
v___x_4331_ = v_reuseFailAlloc_4335_;
goto v_reusejp_4330_;
}
v_reusejp_4330_:
{
lean_object* v___y_4332_; uint8_t v___y_4333_; uint8_t v_tag_4334_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0(v___y_4286_, v_isExporting_4293_, v___x_4309_, v___y_4284_, v___x_4321_, v___x_4331_);
v___y_4332_ = _res.v0;
v___y_4333_ = _res.v1;
}
lean_dec_ref(v___x_4331_);
lean_dec(v___y_4332_);
v_tag_4334_ = 0;
struct lean_results_1 _res = {v_a_4326_, v_tag_4334_};
return _res;
}
}
}
else
{
lean_object* v_a_4337_; lean_object* v___x_4338_; lean_object* v___y_4339_; uint8_t v___y_4340_; uint8_t v_tag_4341_; 
v_a_4337_ = lean_ctor_get(v_r_4325_, 0);
lean_inc(v_a_4337_);
lean_dec_ref_known(v_r_4325_, 1);
v___x_4338_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___lam__0(v___y_4286_, v_isExporting_4293_, v___x_4309_, v___y_4284_, v___x_4321_, v___x_4338_);
v___y_4339_ = _res.v0;
v___y_4340_ = _res.v1;
}
lean_dec(v___y_4339_);
v_tag_4341_ = 1;
struct lean_results_1 _res = {v_a_4337_, v_tag_4341_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg___boxed(lean_object* v_x_4350_, lean_object* v_isExporting_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_){
_start:
{
uint8_t v_isExporting_boxed_4359_; lean_object* v_res_4360_; 
v_isExporting_boxed_4359_ = lean_unbox(v_isExporting_4351_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg(v_x_4350_, v_isExporting_boxed_4359_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_);
v_res_4360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4360_, 0, _res.v0);
}
lean_dec(v___y_4357_);
lean_dec_ref(v___y_4356_);
lean_dec(v___y_4355_);
lean_dec_ref(v___y_4354_);
lean_dec(v___y_4353_);
lean_dec_ref(v___y_4352_);
return v_res_4360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f(lean_object* v_inductiveTypeName_4363_, lean_object* v_ctorName_4364_, uint8_t v_addHypotheses_4365_, lean_object* v_a_4366_, lean_object* v_a_4367_, lean_object* v_a_4368_, lean_object* v_a_4369_, lean_object* v_a_4370_, lean_object* v_a_4371_){
_start:
{
lean_object* v___f_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; uint8_t v___x_4377_; lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___f_4380_; uint8_t v___x_4381_; 
v___f_4373_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__0));
v___x_4374_ = lean_box(0);
v___x_4375_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1));
v___x_4376_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___closed__1));
v___x_4377_ = 1;
v___x_4378_ = lean_box(v___x_4377_);
v___x_4379_ = lean_box(v_addHypotheses_4365_);
lean_inc(v_ctorName_4364_);
v___f_4380_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___boxed), 15, 8);
lean_closure_set(v___f_4380_, 0, v___x_4375_);
lean_closure_set(v___f_4380_, 1, v___x_4376_);
lean_closure_set(v___f_4380_, 2, v_inductiveTypeName_4363_);
lean_closure_set(v___f_4380_, 3, v___x_4378_);
lean_closure_set(v___f_4380_, 4, v___x_4374_);
lean_closure_set(v___f_4380_, 5, v___f_4373_);
lean_closure_set(v___f_4380_, 6, v_ctorName_4364_);
lean_closure_set(v___f_4380_, 7, v___x_4379_);
v___x_4381_ = l_Lean_isPrivateName(v_ctorName_4364_);
lean_dec(v_ctorName_4364_);
if (v___x_4381_ == 0)
{
return l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg(v___f_4380_, v___x_4377_, v_a_4366_, v_a_4367_, v_a_4368_, v_a_4369_, v_a_4370_, v_a_4371_);
}
else
{
uint8_t v___x_4384_; 
v___x_4384_ = 0;
return l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg(v___f_4380_, v___x_4384_, v_a_4366_, v_a_4367_, v_a_4368_, v_a_4369_, v_a_4370_, v_a_4371_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___boxed(lean_object* v_inductiveTypeName_4387_, lean_object* v_ctorName_4388_, lean_object* v_addHypotheses_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_, lean_object* v_a_4394_, lean_object* v_a_4395_, lean_object* v_a_4396_){
_start:
{
uint8_t v_addHypotheses_boxed_4397_; lean_object* v_res_4398_; 
v_addHypotheses_boxed_4397_ = lean_unbox(v_addHypotheses_4389_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f(v_inductiveTypeName_4387_, v_ctorName_4388_, v_addHypotheses_boxed_4397_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_);
v_res_4398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4398_, 0, _res.v0);
}
lean_dec(v_a_4395_);
lean_dec_ref(v_a_4394_);
lean_dec(v_a_4393_);
lean_dec_ref(v_a_4392_);
lean_dec(v_a_4391_);
lean_dec_ref(v_a_4390_);
return v_res_4398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1_spec__1(lean_object* v_00_u03b2_4399_){
_start:
{
lean_object* v___x_4400_; 
v___x_4400_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6);
return v___x_4400_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1___redArg(){
_start:
{
lean_object* v___x_4402_; 
v___x_4402_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6);
return v___x_4402_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1___redArg___boxed(lean_object* v___dummy_4403_){
_start:
{
lean_object* v_res_4404_; 
v_res_4404_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1___redArg();
return v_res_4404_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__1(lean_object* v_00_u03b2_4405_){
_start:
{
lean_object* v___x_4406_; 
v___x_4406_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___lam__1___closed__6);
return v___x_4406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3(lean_object* v_00_u03b1_4407_, lean_object* v_x_4408_, uint8_t v_isExporting_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_){
_start:
{
return l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___redArg(v_x_4408_, v_isExporting_4409_, v___y_4410_, v___y_4411_, v___y_4412_, v___y_4413_, v___y_4414_, v___y_4415_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3___boxed(lean_object* v_00_u03b1_4419_, lean_object* v_x_4420_, lean_object* v_isExporting_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_){
_start:
{
uint8_t v_isExporting_boxed_4429_; lean_object* v_res_4430_; 
v_isExporting_boxed_4429_ = lean_unbox(v_isExporting_4421_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__3(v_00_u03b1_4419_, v_x_4420_, v_isExporting_boxed_4429_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_);
v_res_4430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4430_, 0, _res.v0);
}
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec(v___y_4423_);
lean_dec_ref(v___y_4422_);
return v_res_4430_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing(lean_object* v_inductiveTypeName_4431_, lean_object* v_ctorName_4432_, uint8_t v_addHypotheses_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_){
_start:
{
lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___y_4439_; uint8_t v___y_4440_; 
v___x_4437_ = lean_box(v_addHypotheses_4433_);
v___x_4438_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f___boxed), 10, 3);
lean_closure_set(v___x_4438_, 0, v_inductiveTypeName_4431_);
lean_closure_set(v___x_4438_, 1, v_ctorName_4432_);
lean_closure_set(v___x_4438_, 2, v___x_4437_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___x_4438_, v_a_4434_, v_a_4435_);
v___y_4439_ = _res.v0;
v___y_4440_ = _res.v1;
}
if (v___y_4440_ == 0)
{
if (!lean_is_scalar(v___y_4439_))
{
lean_object* v_val_4444_; lean_object* v___y_4445_; uint8_t v___y_4446_; 
v_val_4444_ = lean_ctor_get(v___y_4439_, 0);
lean_inc(v_val_4444_);
lean_dec_ref_known(v___y_4439_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommand(v_val_4444_, v_a_4434_, v_a_4435_);
v___y_4445_ = _res.v0;
v___y_4446_ = _res.v1;
}
if (v___y_4446_ == 0)
{
uint8_t v___x_4447_; uint8_t v_tag_4448_; lean_object* v___x_4449_; 
lean_dec(v___y_4445_);
v___x_4447_ = 1;
v_tag_4448_ = 0;
v___x_4449_ = lean_box(v___x_4447_);
struct lean_results_1 _res = {v___x_4449_, v_tag_4448_};
return _res;
}
else
{
uint8_t v_tag_4450_; 
v_tag_4450_ = 1;
struct lean_results_1 _res = {v___y_4445_, v_tag_4450_};
return _res;
}
}
else
{
uint8_t v___x_4441_; uint8_t v_tag_4442_; lean_object* v___x_4443_; 
v___x_4441_ = 0;
v_tag_4442_ = 0;
v___x_4443_ = lean_box(v___x_4441_);
struct lean_results_1 _res = {v___x_4443_, v_tag_4442_};
return _res;
}
}
else
{
uint8_t v_tag_4451_; 
v_tag_4451_ = 1;
struct lean_results_1 _res = {v___y_4439_, v_tag_4451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing___boxed(lean_object* v_inductiveTypeName_4452_, lean_object* v_ctorName_4453_, lean_object* v_addHypotheses_4454_, lean_object* v_a_4455_, lean_object* v_a_4456_, lean_object* v_a_4457_){
_start:
{
uint8_t v_addHypotheses_boxed_4458_; lean_object* v_res_4459_; 
v_addHypotheses_boxed_4458_ = lean_unbox(v_addHypotheses_4454_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing(v_inductiveTypeName_4452_, v_ctorName_4453_, v_addHypotheses_boxed_4458_, v_a_4455_, v_a_4456_);
v_res_4459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4459_, 0, _res.v0);
}
lean_dec(v_a_4456_);
lean_dec_ref(v_a_4455_);
return v_res_4459_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg(lean_object* v_declName_4463_, uint8_t v_addHypotheses_4464_, lean_object* v_as_x27_4465_, lean_object* v_b_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_){
_start:
{
if (!lean_is_scalar(v_as_x27_4465_))
{
lean_object* v_head_4471_; lean_object* v_tail_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___y_4475_; uint8_t v___y_4476_; 
lean_dec_ref(v_b_4466_);
v_head_4471_ = lean_ctor_get(v_as_x27_4465_, 0);
v_tail_4472_ = lean_ctor_get(v_as_x27_4465_, 1);
v___x_4473_ = lean_box(0);
v___x_4474_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___closed__0));
lean_inc(v_head_4471_);
lean_inc(v_declName_4463_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing(v_declName_4463_, v_head_4471_, v_addHypotheses_4464_, v___y_4467_, v___y_4468_);
v___y_4475_ = _res.v0;
v___y_4476_ = _res.v1;
}
if (v___y_4476_ == 0)
{
uint8_t v___x_4477_; 
v___x_4477_ = lean_unbox(v___y_4475_);
if (v___x_4477_ == 0)
{
lean_dec(v___y_4475_);
v_as_x27_4465_ = v_tail_4472_;
v_b_4466_ = v___x_4474_;
goto _start;
}
else
{
lean_object* v___x_4480_; lean_object* v___x_4481_; uint8_t v_tag_4482_; 
lean_dec(v_declName_4463_);
v___x_4480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4480_, 0, v___y_4475_);
v___x_4481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4481_, 0, v___x_4480_);
lean_ctor_set(v___x_4481_, 1, v___x_4473_);
v_tag_4482_ = 0;
struct lean_results_1 _res = {v___x_4481_, v_tag_4482_};
return _res;
}
}
else
{
uint8_t v_tag_4483_; 
lean_dec(v_declName_4463_);
v_tag_4483_ = 1;
struct lean_results_1 _res = {v___y_4475_, v_tag_4483_};
return _res;
}
}
else
{
uint8_t v_tag_4470_; 
lean_dec(v_declName_4463_);
v_tag_4470_ = 0;
struct lean_results_1 _res = {v_b_4466_, v_tag_4470_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___boxed(lean_object* v_declName_4484_, lean_object* v_addHypotheses_4485_, lean_object* v_as_x27_4486_, lean_object* v_b_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_){
_start:
{
uint8_t v_addHypotheses_boxed_4491_; lean_object* v_res_4492_; 
v_addHypotheses_boxed_4491_ = lean_unbox(v_addHypotheses_4485_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg(v_declName_4484_, v_addHypotheses_boxed_4491_, v_as_x27_4486_, v_b_4487_, v___y_4488_, v___y_4489_);
v_res_4492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4492_, 0, _res.v0);
}
lean_dec(v___y_4489_);
lean_dec_ref(v___y_4488_);
lean_dec(v_as_x27_4486_);
return v_res_4492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0(lean_object* v_a_4493_, lean_object* v_declName_4494_, uint8_t v_addHypotheses_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_){
_start:
{
lean_object* v_ctors_4499_; lean_object* v___x_4500_; lean_object* v___y_4501_; uint8_t v___y_4502_; 
v_ctors_4499_ = lean_ctor_get(v_a_4493_, 4);
v___x_4500_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg(v_declName_4494_, v_addHypotheses_4495_, v_ctors_4499_, v___x_4500_, v___y_4496_, v___y_4497_);
v___y_4501_ = _res.v0;
v___y_4502_ = _res.v1;
}
if (v___y_4502_ == 0)
{
lean_object* v_fst_4503_; 
v_fst_4503_ = lean_ctor_get(v___y_4501_, 0);
lean_inc(v_fst_4503_);
lean_dec(v___y_4501_);
if (!lean_is_scalar(v_fst_4503_))
{
lean_object* v_val_4507_; uint8_t v_tag_4508_; 
v_val_4507_ = lean_ctor_get(v_fst_4503_, 0);
lean_inc(v_val_4507_);
lean_dec_ref_known(v_fst_4503_, 1);
v_tag_4508_ = 0;
struct lean_results_1 _res = {v_val_4507_, v_tag_4508_};
return _res;
}
else
{
uint8_t v___x_4504_; uint8_t v_tag_4505_; lean_object* v___x_4506_; 
v___x_4504_ = 0;
v_tag_4505_ = 0;
v___x_4506_ = lean_box(v___x_4504_);
struct lean_results_1 _res = {v___x_4506_, v_tag_4505_};
return _res;
}
}
else
{
uint8_t v_tag_4509_; 
v_tag_4509_ = 1;
struct lean_results_1 _res = {v___y_4501_, v_tag_4509_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0___boxed(lean_object* v_a_4510_, lean_object* v_declName_4511_, lean_object* v_addHypotheses_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_, lean_object* v___y_4515_){
_start:
{
uint8_t v_addHypotheses_boxed_4516_; lean_object* v_res_4517_; 
v_addHypotheses_boxed_4516_ = lean_unbox(v_addHypotheses_4512_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0(v_a_4510_, v_declName_4511_, v_addHypotheses_boxed_4516_, v___y_4513_, v___y_4514_);
v_res_4517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4517_, 0, _res.v0);
}
lean_dec(v___y_4514_);
lean_dec_ref(v___y_4513_);
lean_dec_ref(v_a_4510_);
return v_res_4517_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4518_; lean_object* v___x_4519_; 
v___x_4518_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmd_x3f_spec__2___redArg___closed__0);
v___x_4519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4519_, 0, v___x_4518_);
return v___x_4519_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; 
v___x_4520_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0);
v___x_4521_ = lean_unsigned_to_nat(0u);
v___x_4522_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4522_, 0, v___x_4521_);
lean_ctor_set(v___x_4522_, 1, v___x_4521_);
lean_ctor_set(v___x_4522_, 2, v___x_4521_);
lean_ctor_set(v___x_4522_, 3, v___x_4521_);
lean_ctor_set(v___x_4522_, 4, v___x_4520_);
lean_ctor_set(v___x_4522_, 5, v___x_4520_);
lean_ctor_set(v___x_4522_, 6, v___x_4520_);
lean_ctor_set(v___x_4522_, 7, v___x_4520_);
lean_ctor_set(v___x_4522_, 8, v___x_4520_);
lean_ctor_set(v___x_4522_, 9, v___x_4520_);
lean_ctor_set(v___x_4522_, 10, v___x_4520_);
return v___x_4522_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; 
v___x_4523_ = lean_unsigned_to_nat(32u);
v___x_4524_ = lean_mk_empty_array_with_capacity(v___x_4523_);
v___x_4525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4525_, 0, v___x_4524_);
return v___x_4525_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__3(void){
_start:
{
size_t v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4526_ = ((size_t)5ULL);
v___x_4527_ = lean_unsigned_to_nat(0u);
v___x_4528_ = lean_unsigned_to_nat(32u);
v___x_4529_ = lean_mk_empty_array_with_capacity(v___x_4528_);
v___x_4530_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__2);
v___x_4531_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4531_, 0, v___x_4530_);
lean_ctor_set(v___x_4531_, 1, v___x_4529_);
lean_ctor_set(v___x_4531_, 2, v___x_4527_);
lean_ctor_set(v___x_4531_, 3, v___x_4527_);
lean_ctor_set_usize(v___x_4531_, 4, v___x_4526_);
return v___x_4531_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; 
v___x_4532_ = lean_box(1);
v___x_4533_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__3);
v___x_4534_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__0);
v___x_4535_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4535_, 0, v___x_4534_);
lean_ctor_set(v___x_4535_, 1, v___x_4533_);
lean_ctor_set(v___x_4535_, 2, v___x_4532_);
return v___x_4535_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg(lean_object* v_msgData_4536_, lean_object* v___y_4537_){
_start:
{
lean_object* v___x_4539_; lean_object* v_env_4540_; uint8_t v___x_4541_; lean_object* v_env_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v_scopes_4545_; lean_object* v___x_4546_; lean_object* v_opts_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; uint8_t v_tag_4552_; 
v___x_4539_ = lean_st_ref_get(v___y_4537_);
v_env_4540_ = lean_ctor_get(v___x_4539_, 0);
lean_inc_ref(v_env_4540_);
lean_dec(v___x_4539_);
v___x_4541_ = 0;
v_env_4542_ = l_Lean_Environment_setRecordingDeps(v_env_4540_, v___x_4541_);
v___x_4543_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_4544_ = lean_st_ref_get(v___y_4537_);
v_scopes_4545_ = lean_ctor_get(v___x_4544_, 2);
lean_inc(v_scopes_4545_);
lean_dec(v___x_4544_);
v___x_4546_ = l_List_head_x21___redArg(v___x_4543_, v_scopes_4545_);
lean_dec(v_scopes_4545_);
v_opts_4547_ = lean_ctor_get(v___x_4546_, 1);
lean_inc_ref(v_opts_4547_);
lean_dec(v___x_4546_);
v___x_4548_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__1);
v___x_4549_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___closed__4);
v___x_4550_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4550_, 0, v_env_4542_);
lean_ctor_set(v___x_4550_, 1, v___x_4548_);
lean_ctor_set(v___x_4550_, 2, v___x_4549_);
lean_ctor_set(v___x_4550_, 3, v_opts_4547_);
v___x_4551_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___x_4550_);
lean_ctor_set(v___x_4551_, 1, v_msgData_4536_);
v_tag_4552_ = 0;
struct lean_results_1 _res = {v___x_4551_, v_tag_4552_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg___boxed(lean_object* v_msgData_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_){
_start:
{
lean_object* v_res_4556_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg(v_msgData_4553_, v___y_4554_);
v_res_4556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4556_, 0, _res.v0);
}
lean_dec(v___y_4554_);
return v_res_4556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg(lean_object* v_msgData_4557_, lean_object* v_macroStack_4558_, lean_object* v___y_4559_){
_start:
{
lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v_scopes_4563_; lean_object* v___x_4564_; lean_object* v_opts_4565_; lean_object* v___x_4566_; uint8_t v___x_4567_; 
v___x_4561_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_4562_ = lean_st_ref_get(v___y_4559_);
v_scopes_4563_ = lean_ctor_get(v___x_4562_, 2);
lean_inc(v_scopes_4563_);
lean_dec(v___x_4562_);
v___x_4564_ = l_List_head_x21___redArg(v___x_4561_, v_scopes_4563_);
lean_dec(v_scopes_4563_);
v_opts_4565_ = lean_ctor_get(v___x_4564_, 1);
lean_inc_ref(v_opts_4565_);
lean_dec(v___x_4564_);
v___x_4566_ = l_Lean_Elab_pp_macroStack;
v___x_4567_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__4(v_opts_4565_, v___x_4566_);
lean_dec_ref(v_opts_4565_);
if (v___x_4567_ == 0)
{
uint8_t v_tag_4568_; 
lean_dec(v_macroStack_4558_);
v_tag_4568_ = 0;
struct lean_results_1 _res = {v_msgData_4557_, v_tag_4568_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_4558_))
{
lean_object* v_head_4570_; lean_object* v_after_4571_; lean_object* v___x_4573_; uint8_t v_isShared_4574_; uint8_t v_isSharedCheck_4586_; 
v_head_4570_ = lean_ctor_get(v_macroStack_4558_, 0);
lean_inc(v_head_4570_);
v_after_4571_ = lean_ctor_get(v_head_4570_, 1);
v_isSharedCheck_4586_ = !lean_is_exclusive(v_head_4570_);
if (v_isSharedCheck_4586_ == 0)
{
lean_object* v_unused_4587_; 
v_unused_4587_ = lean_ctor_get(v_head_4570_, 0);
lean_dec(v_unused_4587_);
v___x_4573_ = v_head_4570_;
v_isShared_4574_ = v_isSharedCheck_4586_;
goto v_resetjp_4572_;
}
else
{
lean_inc(v_after_4571_);
lean_dec(v_head_4570_);
v___x_4573_ = lean_box(0);
v_isShared_4574_ = v_isSharedCheck_4586_;
goto v_resetjp_4572_;
}
v_resetjp_4572_:
{
lean_object* v___x_4575_; lean_object* v___x_4577_; 
v___x_4575_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5___closed__0));
if (v_isShared_4574_ == 0)
{
lean_ctor_set_tag(v___x_4573_, 8);
lean_ctor_set(v___x_4573_, 1, v___x_4575_);
lean_ctor_set(v___x_4573_, 0, v_msgData_4557_);
v___x_4577_ = v___x_4573_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v_msgData_4557_);
lean_ctor_set(v_reuseFailAlloc_4585_, 1, v___x_4575_);
v___x_4577_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v_msgData_4582_; lean_object* v___x_4583_; uint8_t v_tag_4584_; 
v___x_4578_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2___redArg___closed__2));
v___x_4579_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4579_, 0, v___x_4577_);
lean_ctor_set(v___x_4579_, 1, v___x_4578_);
v___x_4580_ = l_Lean_MessageData_ofSyntax(v_after_4571_);
v___x_4581_ = l_Lean_indentD(v___x_4580_);
v_msgData_4582_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_4582_, 0, v___x_4579_);
lean_ctor_set(v_msgData_4582_, 1, v___x_4581_);
v___x_4583_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1_spec__1_spec__2_spec__5(v_msgData_4582_, v_macroStack_4558_);
v_tag_4584_ = 0;
struct lean_results_1 _res = {v___x_4583_, v_tag_4584_};
return _res;
}
}
}
else
{
uint8_t v_tag_4569_; 
v_tag_4569_ = 0;
struct lean_results_1 _res = {v_msgData_4557_, v_tag_4569_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg___boxed(lean_object* v_msgData_4588_, lean_object* v_macroStack_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_){
_start:
{
lean_object* v_res_4592_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg(v_msgData_4588_, v_macroStack_4589_, v___y_4590_);
v_res_4592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4592_, 0, _res.v0);
}
lean_dec(v___y_4590_);
return v_res_4592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg(lean_object* v_msg_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_){
_start:
{
lean_object* v___y_4597_; uint8_t v___y_4598_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_4594_);
v___y_4597_ = _res.v0;
v___y_4598_ = _res.v1;
}
if (v___y_4598_ == 0)
{
lean_object* v_macroStack_4599_; lean_object* v___x_4600_; lean_object* v___y_4601_; uint8_t v___y_4602_; lean_object* v___y_4603_; uint8_t v___y_4604_; lean_object* v___x_4605_; uint8_t v_tag_4606_; 
v_macroStack_4599_ = lean_ctor_get(v___y_4594_, 4);
v___x_4600_ = l_Lean_Elab_getBetterRef(v___y_4597_, v_macroStack_4599_);
lean_dec(v___y_4597_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg(v_msg_4593_, v___y_4595_);
v___y_4601_ = _res.v0;
v___y_4602_ = _res.v1;
}
lean_inc(v_macroStack_4599_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg(v___y_4601_, v_macroStack_4599_, v___y_4595_);
v___y_4603_ = _res.v0;
v___y_4604_ = _res.v1;
}
v___x_4605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4605_, 0, v___x_4600_);
lean_ctor_set(v___x_4605_, 1, v___y_4603_);
v_tag_4606_ = 1;
struct lean_results_1 _res = {v___x_4605_, v_tag_4606_};
return _res;
}
else
{
uint8_t v_tag_4607_; 
lean_dec_ref(v_msg_4593_);
v_tag_4607_ = 1;
struct lean_results_1 _res = {v___y_4597_, v_tag_4607_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg___boxed(lean_object* v_msg_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_){
_start:
{
lean_object* v_res_4612_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg(v_msg_4608_, v___y_4609_, v___y_4610_);
v_res_4612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4612_, 0, _res.v0);
}
lean_dec(v___y_4610_);
lean_dec_ref(v___y_4609_);
return v_res_4612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__0(lean_object* v_constName_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_){
_start:
{
lean_object* v___x_4617_; lean_object* v_env_4618_; lean_object* v___x_4619_; 
v___x_4617_ = lean_st_ref_get(v___y_4615_);
v_env_4618_ = lean_ctor_get(v___x_4617_, 0);
lean_inc_ref(v_env_4618_);
lean_dec(v___x_4617_);
v___x_4619_ = l_Lean_isInductiveCore_x3f(v_env_4618_, v_constName_4613_);
lean_dec_ref(v_env_4618_);
if (!lean_is_scalar(v___x_4619_))
{
lean_object* v_val_4628_; uint8_t v_tag_4629_; 
lean_dec(v_constName_4613_);
v_val_4628_ = lean_ctor_get(v___x_4619_, 0);
lean_inc(v_val_4628_);
lean_dec_ref_known(v___x_4619_, 1);
v_tag_4629_ = 0;
struct lean_results_1 _res = {v_val_4628_, v_tag_4629_};
return _res;
}
else
{
lean_object* v___x_4620_; uint8_t v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; 
v___x_4620_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1);
v___x_4621_ = 0;
v___x_4622_ = l_Lean_MessageData_ofConstName(v_constName_4613_, v___x_4621_);
v___x_4623_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4623_, 0, v___x_4620_);
lean_ctor_set(v___x_4623_, 1, v___x_4622_);
v___x_4624_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__3);
v___x_4625_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4625_, 0, v___x_4623_);
lean_ctor_set(v___x_4625_, 1, v___x_4624_);
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg(v___x_4625_, v___y_4614_, v___y_4615_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__0___boxed(lean_object* v_constName_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_){
_start:
{
lean_object* v_res_4634_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__0(v_constName_4630_, v___y_4631_, v___y_4632_);
v_res_4634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4634_, 0, _res.v0);
}
lean_dec(v___y_4632_);
lean_dec_ref(v___y_4631_);
return v_res_4634_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__1(void){
_start:
{
lean_object* v___x_4636_; lean_object* v___x_4637_; 
v___x_4636_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__0));
v___x_4637_ = l_Lean_stringToMessageData(v___x_4636_);
return v___x_4637_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1(lean_object* v_declName_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_){
_start:
{
lean_object* v___y_4645_; uint8_t v___y_4646_; 
lean_inc(v_declName_4638_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__0(v_declName_4638_, v___y_4639_, v___y_4640_);
v___y_4645_ = _res.v0;
v___y_4646_ = _res.v1;
}
if (v___y_4646_ == 0)
{
uint8_t v___x_4647_; lean_object* v___y_4648_; uint8_t v___y_4649_; 
v___x_4647_ = 0;
lean_inc(v_declName_4638_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0(v___y_4645_, v_declName_4638_, v___x_4647_, v___y_4639_, v___y_4640_);
v___y_4648_ = _res.v0;
v___y_4649_ = _res.v1;
}
if (v___y_4649_ == 0)
{
uint8_t v___x_4650_; 
v___x_4650_ = lean_unbox(v___y_4648_);
lean_dec(v___y_4648_);
if (v___x_4650_ == 0)
{
uint8_t v___x_4651_; lean_object* v___y_4652_; uint8_t v___y_4653_; 
v___x_4651_ = 1;
lean_inc(v_declName_4638_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__0(v___y_4645_, v_declName_4638_, v___x_4651_, v___y_4639_, v___y_4640_);
v___y_4652_ = _res.v0;
v___y_4653_ = _res.v1;
}
lean_dec(v___y_4645_);
if (v___y_4653_ == 0)
{
uint8_t v___x_4654_; 
v___x_4654_ = lean_unbox(v___y_4652_);
lean_dec(v___y_4652_);
if (v___x_4654_ == 0)
{
lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; 
v___x_4655_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__1, &l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__1_once, _init_l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___closed__1);
v___x_4656_ = l_Lean_MessageData_ofConstName(v_declName_4638_, v___x_4647_);
v___x_4657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4657_, 0, v___x_4655_);
lean_ctor_set(v___x_4657_, 1, v___x_4656_);
v___x_4658_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_mkInstanceCmdWith_spec__1___closed__1);
v___x_4659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4659_, 0, v___x_4657_);
lean_ctor_set(v___x_4659_, 1, v___x_4658_);
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg(v___x_4659_, v___y_4639_, v___y_4640_);
}
else
{
lean_dec(v_declName_4638_);
goto v___jp_4642_;
}
}
else
{
uint8_t v_tag_4662_; 
lean_dec(v_declName_4638_);
v_tag_4662_ = 1;
struct lean_results_1 _res = {v___y_4652_, v_tag_4662_};
return _res;
}
}
else
{
lean_dec(v___y_4645_);
lean_dec(v_declName_4638_);
goto v___jp_4642_;
}
}
else
{
uint8_t v_tag_4663_; 
lean_dec(v___y_4645_);
lean_dec(v_declName_4638_);
v_tag_4663_ = 1;
struct lean_results_1 _res = {v___y_4648_, v_tag_4663_};
return _res;
}
}
else
{
uint8_t v_tag_4664_; 
lean_dec(v_declName_4638_);
v_tag_4664_ = 1;
struct lean_results_1 _res = {v___y_4645_, v_tag_4664_};
return _res;
}
v___jp_4642_:
{
lean_object* v___x_4643_; uint8_t v_tag_4644_; 
v___x_4643_ = lean_box(0);
v_tag_4644_ = 0;
struct lean_results_1 _res = {v___x_4643_, v_tag_4644_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___boxed(lean_object* v_declName_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_){
_start:
{
lean_object* v_res_4669_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1(v_declName_4665_, v___y_4666_, v___y_4667_);
v_res_4669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4669_, 0, _res.v0);
}
lean_dec(v___y_4667_);
lean_dec_ref(v___y_4666_);
return v_res_4669_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance(lean_object* v_declName_4670_, lean_object* v_a_4671_, lean_object* v_a_4672_){
_start:
{
lean_object* v___f_4674_; 
lean_inc(v_declName_4670_);
v___f_4674_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___lam__1___boxed), 4, 1);
lean_closure_set(v___f_4674_, 0, v_declName_4670_);
return l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(v_declName_4670_, v___f_4674_, v_a_4671_, v_a_4672_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance___boxed(lean_object* v_declName_4677_, lean_object* v_a_4678_, lean_object* v_a_4679_, lean_object* v_a_4680_){
_start:
{
lean_object* v_res_4681_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance(v_declName_4677_, v_a_4678_, v_a_4679_);
v_res_4681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4681_, 0, _res.v0);
}
lean_dec(v_a_4679_);
lean_dec_ref(v_a_4678_);
return v_res_4681_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1(lean_object* v_declName_4682_, uint8_t v_addHypotheses_4683_, lean_object* v_as_4684_, lean_object* v_as_x27_4685_, lean_object* v_b_4686_, lean_object* v_a_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___redArg(v_declName_4682_, v_addHypotheses_4683_, v_as_x27_4685_, v_b_4686_, v___y_4688_, v___y_4689_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1___boxed(lean_object* v_declName_4693_, lean_object* v_addHypotheses_4694_, lean_object* v_as_4695_, lean_object* v_as_x27_4696_, lean_object* v_b_4697_, lean_object* v_a_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_, lean_object* v___y_4701_){
_start:
{
uint8_t v_addHypotheses_boxed_4702_; lean_object* v_res_4703_; 
v_addHypotheses_boxed_4702_ = lean_unbox(v_addHypotheses_4694_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__1(v_declName_4693_, v_addHypotheses_boxed_4702_, v_as_4695_, v_as_x27_4696_, v_b_4697_, v_a_4698_, v___y_4699_, v___y_4700_);
v_res_4703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4703_, 0, _res.v0);
}
lean_dec(v___y_4700_);
lean_dec_ref(v___y_4699_);
lean_dec(v_as_x27_4696_);
lean_dec(v_as_4695_);
return v_res_4703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2(lean_object* v_msgData_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___redArg(v_msgData_4704_, v___y_4706_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2___boxed(lean_object* v_msgData_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_, lean_object* v___y_4713_){
_start:
{
lean_object* v_res_4714_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__2(v_msgData_4710_, v___y_4711_, v___y_4712_);
v_res_4714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4714_, 0, _res.v0);
}
lean_dec(v___y_4712_);
lean_dec_ref(v___y_4711_);
return v_res_4714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2(lean_object* v_00_u03b1_4715_, lean_object* v_msg_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___redArg(v_msg_4716_, v___y_4717_, v___y_4718_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2___boxed(lean_object* v_00_u03b1_4722_, lean_object* v_msg_4723_, lean_object* v___y_4724_, lean_object* v___y_4725_, lean_object* v___y_4726_){
_start:
{
lean_object* v_res_4727_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2(v_00_u03b1_4722_, v_msg_4723_, v___y_4724_, v___y_4725_);
v_res_4727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4727_, 0, _res.v0);
}
lean_dec(v___y_4725_);
lean_dec_ref(v___y_4724_);
return v_res_4727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3(lean_object* v_msgData_4728_, lean_object* v_macroStack_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___redArg(v_msgData_4728_, v_macroStack_4729_, v___y_4731_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3___boxed(lean_object* v_msgData_4735_, lean_object* v_macroStack_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_){
_start:
{
lean_object* v_res_4740_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance_spec__2_spec__3(v_msgData_4735_, v_macroStack_4736_, v___y_4737_, v___y_4738_);
v_res_4740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4740_, 0, _res.v0);
}
lean_dec(v___y_4738_);
lean_dec_ref(v___y_4737_);
return v_res_4740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg(lean_object* v_declName_4741_, lean_object* v___y_4742_){
_start:
{
lean_object* v___x_4744_; lean_object* v_env_4745_; uint8_t v___x_4746_; uint8_t v_tag_4747_; lean_object* v___x_4748_; 
v___x_4744_ = lean_st_ref_get(v___y_4742_);
v_env_4745_ = lean_ctor_get(v___x_4744_, 0);
lean_inc_ref(v_env_4745_);
lean_dec(v___x_4744_);
v___x_4746_ = l_Lean_isInductiveCore(v_env_4745_, v_declName_4741_);
lean_dec_ref(v_env_4745_);
v_tag_4747_ = 0;
v___x_4748_ = lean_box(v___x_4746_);
struct lean_results_1 _res = {v___x_4748_, v_tag_4747_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg___boxed(lean_object* v_declName_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_){
_start:
{
lean_object* v_res_4752_; 
{
struct lean_results_1 _res = l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg(v_declName_4749_, v___y_4750_);
v_res_4752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4752_, 0, _res.v0);
}
lean_dec(v___y_4750_);
lean_dec(v_declName_4749_);
return v_res_4752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0(lean_object* v_declName_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_){
_start:
{
return l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg(v_declName_4753_, v___y_4755_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___boxed(lean_object* v_declName_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
lean_object* v_res_4763_; 
{
struct lean_results_1 _res = l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0(v_declName_4759_, v___y_4760_, v___y_4761_);
v_res_4763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4763_, 0, _res.v0);
}
lean_dec(v___y_4761_);
lean_dec_ref(v___y_4760_);
lean_dec(v_declName_4759_);
return v_res_4763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0(uint8_t v_____do__lift_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_){
_start:
{
if (v_____do__lift_4764_ == 0)
{
uint8_t v___x_4768_; uint8_t v_tag_4769_; lean_object* v___x_4770_; 
v___x_4768_ = 1;
v_tag_4769_ = 0;
v___x_4770_ = lean_box(v___x_4768_);
struct lean_results_1 _res = {v___x_4770_, v_tag_4769_};
return _res;
}
else
{
uint8_t v___x_4771_; uint8_t v_tag_4772_; lean_object* v___x_4773_; 
v___x_4771_ = 0;
v_tag_4772_ = 0;
v___x_4773_ = lean_box(v___x_4771_);
struct lean_results_1 _res = {v___x_4773_, v_tag_4772_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0___boxed(lean_object* v_____do__lift_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_){
_start:
{
uint8_t v_____do__lift_1154__boxed_4778_; lean_object* v_res_4779_; 
v_____do__lift_1154__boxed_4778_ = lean_unbox(v_____do__lift_4774_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0(v_____do__lift_1154__boxed_4778_, v___y_4775_, v___y_4776_);
v_res_4779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4779_, 0, _res.v0);
}
lean_dec(v___y_4776_);
lean_dec_ref(v___y_4775_);
return v_res_4779_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__2(lean_object* v_as_4780_, size_t v_i_4781_, size_t v_stop_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_){
_start:
{
uint8_t v___x_4786_; 
v___x_4786_ = lean_usize_dec_eq(v_i_4781_, v_stop_4782_);
if (v___x_4786_ == 0)
{
uint8_t v___x_4787_; lean_object* v___x_4788_; lean_object* v___y_4789_; uint8_t v___y_4790_; 
v___x_4787_ = 1;
v___x_4788_ = lean_array_uget_borrowed(v_as_4780_, v_i_4781_);
{
struct lean_results_1 _res = l_Lean_isInductive___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__0___redArg(v___x_4788_, v___y_4784_);
v___y_4789_ = _res.v0;
v___y_4790_ = _res.v1;
}
if (v___y_4790_ == 0)
{
uint8_t v___x_4791_; 
v___x_4791_ = lean_unbox(v___y_4789_);
lean_dec(v___y_4789_);
if (v___x_4791_ == 0)
{
uint8_t v_tag_4792_; lean_object* v___x_4793_; 
v_tag_4792_ = 0;
v___x_4793_ = lean_box(v___x_4787_);
struct lean_results_1 _res = {v___x_4793_, v_tag_4792_};
return _res;
}
else
{
size_t v___x_4794_; size_t v___x_4795_; 
v___x_4794_ = ((size_t)1ULL);
v___x_4795_ = lean_usize_add(v_i_4781_, v___x_4794_);
v_i_4781_ = v___x_4795_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_4789_, v___y_4790_};
return _res;
}
}
else
{
uint8_t v___x_4798_; uint8_t v_tag_4799_; lean_object* v___x_4800_; 
v___x_4798_ = 0;
v_tag_4799_ = 0;
v___x_4800_ = lean_box(v___x_4798_);
struct lean_results_1 _res = {v___x_4800_, v_tag_4799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__2___boxed(lean_object* v_as_4801_, lean_object* v_i_4802_, lean_object* v_stop_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_){
_start:
{
size_t v_i_boxed_4807_; size_t v_stop_boxed_4808_; lean_object* v_res_4809_; 
v_i_boxed_4807_ = lean_unbox_usize(v_i_4802_);
lean_dec(v_i_4802_);
v_stop_boxed_4808_ = lean_unbox_usize(v_stop_4803_);
lean_dec(v_stop_4803_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__2(v_as_4801_, v_i_boxed_4807_, v_stop_boxed_4808_, v___y_4804_, v___y_4805_);
v_res_4809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4809_, 0, _res.v0);
}
lean_dec(v___y_4805_);
lean_dec_ref(v___y_4804_);
lean_dec_ref(v_as_4801_);
return v_res_4809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__1(lean_object* v_as_4810_, size_t v_i_4811_, size_t v_stop_4812_, lean_object* v_b_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_){
_start:
{
uint8_t v___x_4817_; 
v___x_4817_ = lean_usize_dec_eq(v_i_4811_, v_stop_4812_);
if (v___x_4817_ == 0)
{
lean_object* v___x_4818_; lean_object* v___y_4819_; uint8_t v___y_4820_; 
v___x_4818_ = lean_array_uget_borrowed(v_as_4810_, v_i_4811_);
lean_inc(v___x_4818_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstance(v___x_4818_, v___y_4814_, v___y_4815_);
v___y_4819_ = _res.v0;
v___y_4820_ = _res.v1;
}
if (v___y_4820_ == 0)
{
size_t v___x_4821_; size_t v___x_4822_; 
v___x_4821_ = ((size_t)1ULL);
v___x_4822_ = lean_usize_add(v_i_4811_, v___x_4821_);
v_i_4811_ = v___x_4822_;
v_b_4813_ = v___y_4819_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4819_, v___y_4820_};
return _res;
}
}
else
{
uint8_t v_tag_4825_; 
v_tag_4825_ = 0;
struct lean_results_1 _res = {v_b_4813_, v_tag_4825_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__1___boxed(lean_object* v_as_4826_, lean_object* v_i_4827_, lean_object* v_stop_4828_, lean_object* v_b_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_){
_start:
{
size_t v_i_boxed_4833_; size_t v_stop_boxed_4834_; lean_object* v_res_4835_; 
v_i_boxed_4833_ = lean_unbox_usize(v_i_4827_);
lean_dec(v_i_4827_);
v_stop_boxed_4834_ = lean_unbox_usize(v_stop_4828_);
lean_dec(v_stop_4828_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__1(v_as_4826_, v_i_boxed_4833_, v_stop_boxed_4834_, v_b_4829_, v___y_4830_, v___y_4831_);
v_res_4835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4835_, 0, _res.v0);
}
lean_dec(v___y_4831_);
lean_dec_ref(v___y_4830_);
lean_dec_ref(v_as_4826_);
return v_res_4835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInhabitedInstanceHandler(lean_object* v_declNames_4836_, lean_object* v_a_4837_, lean_object* v_a_4838_){
_start:
{
lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___y_4856_; uint8_t v___x_4859_; 
v___x_4840_ = lean_unsigned_to_nat(0u);
v___x_4841_ = lean_array_get_size(v_declNames_4836_);
v___x_4859_ = lean_nat_dec_lt(v___x_4840_, v___x_4841_);
if (v___x_4859_ == 0)
{
lean_object* v___x_4860_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0(v___x_4859_, v_a_4837_, v_a_4838_);
v___x_4860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4860_, 0, _res.v0);
}
v___y_4856_ = v___x_4860_;
goto v___jp_4855_;
}
else
{
if (v___x_4859_ == 0)
{
goto v___jp_4842_;
}
else
{
size_t v___x_4861_; size_t v___x_4862_; lean_object* v___y_4863_; uint8_t v___y_4864_; 
v___x_4861_ = ((size_t)0ULL);
v___x_4862_ = lean_usize_of_nat(v___x_4841_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__2(v_declNames_4836_, v___x_4861_, v___x_4862_, v_a_4837_, v_a_4838_);
v___y_4863_ = _res.v0;
v___y_4864_ = _res.v1;
}
if (v___y_4864_ == 0)
{
uint8_t v___x_4865_; lean_object* v___x_4866_; 
v___x_4865_ = lean_unbox(v___y_4863_);
lean_dec(v___y_4863_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___lam__0(v___x_4865_, v_a_4837_, v_a_4838_);
v___x_4866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4866_, 0, _res.v0);
}
v___y_4856_ = v___x_4866_;
goto v___jp_4855_;
}
else
{
struct lean_results_1 _res = {v___y_4863_, v___y_4864_};
return _res;
}
}
}
v___jp_4842_:
{
uint8_t v___x_4843_; uint8_t v___x_4844_; 
v___x_4843_ = 1;
v___x_4844_ = lean_nat_dec_lt(v___x_4840_, v___x_4841_);
if (v___x_4844_ == 0)
{
uint8_t v_tag_4845_; lean_object* v___x_4846_; 
v_tag_4845_ = 0;
v___x_4846_ = lean_box(v___x_4843_);
struct lean_results_1 _res = {v___x_4846_, v_tag_4845_};
return _res;
}
else
{
lean_object* v___x_4847_; size_t v___x_4848_; size_t v___x_4849_; lean_object* v___y_4850_; uint8_t v___y_4851_; 
v___x_4847_ = lean_box(0);
v___x_4848_ = ((size_t)0ULL);
v___x_4849_ = lean_usize_of_nat(v___x_4841_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Deriving_mkInhabitedInstanceHandler_spec__1(v_declNames_4836_, v___x_4848_, v___x_4849_, v___x_4847_, v_a_4837_, v_a_4838_);
v___y_4850_ = _res.v0;
v___y_4851_ = _res.v1;
}
if (v___y_4851_ == 0)
{
uint8_t v_tag_4852_; lean_object* v___x_4853_; 
lean_dec(v___y_4850_);
v_tag_4852_ = 0;
v___x_4853_ = lean_box(v___x_4843_);
struct lean_results_1 _res = {v___x_4853_, v_tag_4852_};
return _res;
}
else
{
uint8_t v_tag_4854_; 
v_tag_4854_ = 1;
struct lean_results_1 _res = {v___y_4850_, v_tag_4854_};
return _res;
}
}
}
v___jp_4855_:
{
lean_object* v_a_4857_; uint8_t v___x_4858_; 
v_a_4857_ = lean_ctor_get(v___y_4856_, 0);
v___x_4858_ = lean_unbox(v_a_4857_);
if (v___x_4858_ == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4856_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4856_);
lean_dec_ref(v___y_4856_);
return _res;
}
else
{
lean_dec_ref(v___y_4856_);
goto v___jp_4842_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___boxed(lean_object* v_declNames_4867_, lean_object* v_a_4868_, lean_object* v_a_4869_, lean_object* v_a_4870_){
_start:
{
lean_object* v_res_4871_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInhabitedInstanceHandler(v_declNames_4867_, v_a_4868_, v_a_4869_);
v_res_4871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4871_, 0, _res.v0);
}
lean_dec(v_a_4869_);
lean_dec_ref(v_a_4868_);
lean_dec_ref(v_declNames_4867_);
return v_res_4871_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4936_; lean_object* v___x_4937_; lean_object* v___y_4938_; uint8_t v___y_4939_; 
v___x_4936_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___closed__1));
v___x_4937_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__0_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Elab_registerDerivingHandler(v___x_4936_, v___x_4937_);
v___y_4938_ = _res.v0;
v___y_4939_ = _res.v1;
}
if (v___y_4939_ == 0)
{
lean_object* v___x_4940_; uint8_t v___x_4941_; lean_object* v___x_4942_; 
lean_dec(v___y_4938_);
v___x_4940_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_mkInhabitedInstanceUsing_addLocalInstancesForParamsAux___redArg___lam__0___closed__3));
v___x_4941_ = 0;
v___x_4942_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn___closed__24_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_4940_, v___x_4941_, v___x_4942_);
}
else
{
struct lean_results_1 _res = {v___y_4938_, v___y_4939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2____boxed(lean_object* v_a_4945_){
_start:
{
lean_object* v_res_4946_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2_();
v_res_4946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4946_, 0, _res.v0);
}
return v_res_4946_;
}
}
lean_object* runtime_initialize_Lean_Elab_Deriving_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Deriving_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Deriving_Inhabited(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Deriving_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Deriving_Inhabited_0__Lean_Elab_Deriving_initFn_00___x40_Lean_Elab_Deriving_Inhabited_1810264634____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Deriving_Inhabited(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Deriving_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Deriving_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Deriving_Inhabited(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Deriving_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Deriving_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Inhabited(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Deriving_Inhabited(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Deriving_Inhabited(builtin);
}
#ifdef __cplusplus
}
#endif
