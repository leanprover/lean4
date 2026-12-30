// Lean compiler output
// Module: Lean.Meta.Closure
// Imports: public import Lean.Meta.Check public import Lean.Meta.Tactic.AuxLemma import Lean.Util.ForEachExpr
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
uint64_t l_Lean_Level_hash(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_get_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint8_t l_Lean_Expr_hasLevelParam(lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
uint8_t lean_level_eq(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
uint8_t l_Lean_Level_hasMVar(lean_object*);
uint8_t l_Lean_Level_hasParam(lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_simpLevelMax_x27(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_simpLevelIMax_x27(lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getValue_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getZetaDeltaFVarIds___redArg(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_sharecommon_quick(lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_Meta_mkAuxLemma(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Nat_foldRev___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Level_hash___boxed(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
uint32_t l_Lean_getMaxHeight(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
static const lean_ctor_object l_Lean_Meta_Closure_instInhabitedToProcessElement_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Closure_instInhabitedToProcessElement_default___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_instInhabitedToProcessElement_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Closure_instInhabitedToProcessElement_default = (const lean_object*)&l_Lean_Meta_Closure_instInhabitedToProcessElement_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Closure_instInhabitedToProcessElement = (const lean_object*)&l_Lean_Meta_Closure_instInhabitedToProcessElement_default___closed__0_value;
static const lean_closure_object l_Lean_Meta_Closure_visitLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_visitLevel___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_visitLevel___closed__0_value;
static const lean_closure_object l_Lean_Meta_Closure_visitLevel___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_visitLevel___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_visitLevel___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_visitLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Closure_visitExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_visitExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_visitExpr___closed__0_value;
static const lean_closure_object l_Lean_Meta_Closure_visitExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_visitExpr___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_visitExpr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_visitExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "u"};
static const lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 178, 247, 241, 102, 42, 87, 174)}};
static const lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNewLevelParam___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNewLevelParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_collectLevelAux_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevelAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevelAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevel___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_preprocess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNextUserName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNextUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushToProcess___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushToProcess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExprAux___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExprAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExprAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pickNextToProcess_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushFVarArg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushFVarArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_process(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_LocalDecl_toExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__0_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__1_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__2 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__2_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__3 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__3_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__4 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__4_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__5 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__5_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__6 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__6_value;
static const lean_closure_object l_Lean_Meta_Closure_mkBinding___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__7 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkBinding___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__1_value),((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__2_value)}};
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__8 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkBinding___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__8_value),((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__3_value),((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__4_value),((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__5_value),((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__6_value)}};
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__9 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkBinding___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__9_value),((lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__7_value)}};
static const lean_object* l_Lean_Meta_Closure_mkBinding___closed__10 = (const lean_object*)&l_Lean_Meta_Closure_mkBinding___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkLambda(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkLambda___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkForall(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkForall___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosureAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "assertion violation: !decl.isLet (allowNondep := true) -- should all be cdecls\n    "};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__4 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "_private.Lean.Meta.Closure.0.Lean.Meta.Closure.sortDecls.visit"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__3 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Meta.Closure"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "cycle detected in sorting abstracted variables"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__6 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Closure"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9_value),LEAN_SCALAR_PTR_LITERAL(248, 96, 54, 247, 94, 45, 114, 27)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__11 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__11_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Sorting decl "};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__14 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__16 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__16_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "_private.Lean.Meta.Closure.0.Lean.Meta.Closure.sortDecls"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "assertion violation: sortedDecls.size = sortedArgs.size\n  "};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__1 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "assertion violation: toSortDecls.size = toSortArgs.size\n  "};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__3 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Sorted fvars: "};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__7 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "MVars to abstract, topologically sorting the abstracted variables"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__9 = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosure___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__0;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosure___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__1;
static const lean_array_object l_Lean_Meta_Closure_mkValueTypeClosure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__2 = (const lean_object*)&l_Lean_Meta_Closure_mkValueTypeClosure___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosure___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__3;
static const lean_string_object l_Lean_Meta_Closure_mkValueTypeClosure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.Closure.mkValueTypeClosure"};
static const lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__4 = (const lean_object*)&l_Lean_Meta_Closure_mkValueTypeClosure___closed__4_value;
static const lean_string_object l_Lean_Meta_Closure_mkValueTypeClosure___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 124, .m_capacity = 124, .m_length = 123, .m_data = "assertion violation: !value.hasFVar  -- In case https://github.com/leanprover/lean4/issues/10705 resurfaces in a new way\n  "};
static const lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__5 = (const lean_object*)&l_Lean_Meta_Closure_mkValueTypeClosure___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Closure_mkValueTypeClosure___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosure(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxDefinition(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxDefinitionFor(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinitionFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxTheorem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxTheorem___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkAuxTheorem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "share common exprs"};
static const lean_object* l_Lean_Meta_mkAuxTheorem___closed__0 = (const lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__0_value;
static const lean_closure_object l_Lean_Meta_mkAuxTheorem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_mkAuxTheorem___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__0_value)} };
static const lean_object* l_Lean_Meta_mkAuxTheorem___closed__1 = (const lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__1_value;
static const lean_string_object l_Lean_Meta_mkAuxTheorem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "maxSharing"};
static const lean_object* l_Lean_Meta_mkAuxTheorem___closed__2 = (const lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkAuxTheorem___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_mkAuxTheorem___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9_value),LEAN_SCALAR_PTR_LITERAL(248, 96, 54, 247, 94, 45, 114, 27)}};
static const lean_ctor_object l_Lean_Meta_mkAuxTheorem___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__2_value),LEAN_SCALAR_PTR_LITERAL(82, 113, 208, 69, 124, 91, 11, 8)}};
static const lean_object* l_Lean_Meta_mkAuxTheorem___closed__3 = (const lean_object*)&l_Lean_Meta_mkAuxTheorem___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxTheorem(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9_value),LEAN_SCALAR_PTR_LITERAL(249, 97, 222, 101, 51, 127, 178, 83)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(220, 178, 96, 6, 241, 231, 113, 20)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 127, 178, 186, 28, 24, 102, 169)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(21, 173, 206, 0, 127, 57, 105, 236)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(60, 19, 238, 0, 111, 115, 19, 38)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(53, 126, 95, 11, 82, 59, 71, 144)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 8, 231, 231, 52, 89, 133, 183)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(12, 6, 147, 100, 167, 240, 247, 134)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__9_value),LEAN_SCALAR_PTR_LITERAL(211, 133, 26, 59, 130, 208, 63, 13)}};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_visitLevel(lean_object* v_f_7_, lean_object* v_u_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v___x_49_; 
v___x_16_ = ((lean_object*)(l_Lean_Meta_Closure_visitLevel___closed__0));
v___x_17_ = ((lean_object*)(l_Lean_Meta_Closure_visitLevel___closed__1));
v___x_49_ = l_Lean_Level_hasMVar(v_u_8_);
if (v___x_49_ == 0)
{
uint8_t v___x_50_; 
v___x_50_ = l_Lean_Level_hasParam(v_u_8_);
if (v___x_50_ == 0)
{
uint8_t v_tag_51_; 
lean_dec_ref(v_f_7_);
v_tag_51_ = 0;
struct lean_results_1 _res = {v_u_8_, v_tag_51_};
return _res;
}
else
{
goto v___jp_18_;
}
}
else
{
goto v___jp_18_;
}
v___jp_18_:
{
lean_object* v___x_19_; lean_object* v_visitedLevel_20_; lean_object* v___x_21_; 
v___x_19_ = lean_st_ref_get(v_a_10_);
v_visitedLevel_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc_ref(v_visitedLevel_20_);
lean_dec(v___x_19_);
lean_inc(v_u_8_);
v___x_21_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_16_, v___x_17_, v_visitedLevel_20_, v_u_8_);
lean_dec_ref(v_visitedLevel_20_);
if (!lean_is_scalar(v___x_21_))
{
lean_object* v_val_47_; uint8_t v_tag_48_; 
lean_dec(v_u_8_);
lean_dec_ref(v_f_7_);
v_val_47_ = lean_ctor_get(v___x_21_, 0);
lean_inc(v_val_47_);
lean_dec_ref_known(v___x_21_, 1);
v_tag_48_ = 0;
struct lean_results_1 _res = {v_val_47_, v_tag_48_};
return _res;
}
else
{
lean_object* v___x_22_; 
lean_inc(v_a_14_);
lean_inc_ref(v_a_13_);
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_u_8_);
v___x_22_ = lean_apply_8(v_f_7_, v_u_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_, lean_box(0));
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v___x_24_; lean_object* v_visitedLevel_25_; lean_object* v_visitedExpr_26_; lean_object* v_levelParams_27_; lean_object* v_nextLevelIdx_28_; lean_object* v_levelArgs_29_; lean_object* v_newLocalDecls_30_; lean_object* v_newLocalDeclsForMVars_31_; lean_object* v_newLetDecls_32_; lean_object* v_nextExprIdx_33_; lean_object* v_exprMVarArgs_34_; lean_object* v_exprFVarArgs_35_; lean_object* v_toProcess_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_46_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_23_);
lean_dec_ref_known(v___x_22_, 1);
v___x_24_ = lean_st_ref_take(v_a_10_);
v_visitedLevel_25_ = lean_ctor_get(v___x_24_, 0);
v_visitedExpr_26_ = lean_ctor_get(v___x_24_, 1);
v_levelParams_27_ = lean_ctor_get(v___x_24_, 2);
v_nextLevelIdx_28_ = lean_ctor_get(v___x_24_, 3);
v_levelArgs_29_ = lean_ctor_get(v___x_24_, 4);
v_newLocalDecls_30_ = lean_ctor_get(v___x_24_, 5);
v_newLocalDeclsForMVars_31_ = lean_ctor_get(v___x_24_, 6);
v_newLetDecls_32_ = lean_ctor_get(v___x_24_, 7);
v_nextExprIdx_33_ = lean_ctor_get(v___x_24_, 8);
v_exprMVarArgs_34_ = lean_ctor_get(v___x_24_, 9);
v_exprFVarArgs_35_ = lean_ctor_get(v___x_24_, 10);
v_toProcess_36_ = lean_ctor_get(v___x_24_, 11);
v_isSharedCheck_46_ = !lean_is_exclusive(v___x_24_);
if (v_isSharedCheck_46_ == 0)
{
v___x_38_ = v___x_24_;
v_isShared_39_ = v_isSharedCheck_46_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_toProcess_36_);
lean_inc(v_exprFVarArgs_35_);
lean_inc(v_exprMVarArgs_34_);
lean_inc(v_nextExprIdx_33_);
lean_inc(v_newLetDecls_32_);
lean_inc(v_newLocalDeclsForMVars_31_);
lean_inc(v_newLocalDecls_30_);
lean_inc(v_levelArgs_29_);
lean_inc(v_nextLevelIdx_28_);
lean_inc(v_levelParams_27_);
lean_inc(v_visitedExpr_26_);
lean_inc(v_visitedLevel_25_);
lean_dec(v___x_24_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_46_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v___x_40_; lean_object* v___x_42_; 
lean_inc(v_a_23_);
v___x_40_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_16_, v___x_17_, v_visitedLevel_25_, v_u_8_, v_a_23_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 0, v___x_40_);
v___x_42_ = v___x_38_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v___x_40_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v_visitedExpr_26_);
lean_ctor_set(v_reuseFailAlloc_45_, 2, v_levelParams_27_);
lean_ctor_set(v_reuseFailAlloc_45_, 3, v_nextLevelIdx_28_);
lean_ctor_set(v_reuseFailAlloc_45_, 4, v_levelArgs_29_);
lean_ctor_set(v_reuseFailAlloc_45_, 5, v_newLocalDecls_30_);
lean_ctor_set(v_reuseFailAlloc_45_, 6, v_newLocalDeclsForMVars_31_);
lean_ctor_set(v_reuseFailAlloc_45_, 7, v_newLetDecls_32_);
lean_ctor_set(v_reuseFailAlloc_45_, 8, v_nextExprIdx_33_);
lean_ctor_set(v_reuseFailAlloc_45_, 9, v_exprMVarArgs_34_);
lean_ctor_set(v_reuseFailAlloc_45_, 10, v_exprFVarArgs_35_);
lean_ctor_set(v_reuseFailAlloc_45_, 11, v_toProcess_36_);
v___x_42_ = v_reuseFailAlloc_45_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
lean_object* v___x_43_; uint8_t v_tag_44_; 
v___x_43_ = lean_st_ref_put(v_a_10_, v___x_42_);
v_tag_44_ = 0;
struct lean_results_1 _res = {v_a_23_, v_tag_44_};
return _res;
}
}
}
else
{
lean_dec(v_u_8_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_22_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_22_);
lean_dec_ref(v___x_22_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitLevel___boxed(lean_object* v_f_52_, lean_object* v_u_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_visitLevel(v_f_52_, v_u_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_visitExpr(lean_object* v_f_64_, lean_object* v_e_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v___x_106_; 
v___x_73_ = ((lean_object*)(l_Lean_Meta_Closure_visitExpr___closed__0));
v___x_74_ = ((lean_object*)(l_Lean_Meta_Closure_visitExpr___closed__1));
v___x_106_ = l_Lean_Expr_hasLevelParam(v_e_65_);
if (v___x_106_ == 0)
{
uint8_t v___x_107_; 
v___x_107_ = l_Lean_Expr_hasFVar(v_e_65_);
if (v___x_107_ == 0)
{
uint8_t v___x_108_; 
v___x_108_ = l_Lean_Expr_hasMVar(v_e_65_);
if (v___x_108_ == 0)
{
uint8_t v_tag_109_; 
lean_dec_ref(v_f_64_);
v_tag_109_ = 0;
struct lean_results_1 _res = {v_e_65_, v_tag_109_};
return _res;
}
else
{
goto v___jp_75_;
}
}
else
{
goto v___jp_75_;
}
}
else
{
goto v___jp_75_;
}
v___jp_75_:
{
lean_object* v___x_76_; lean_object* v_visitedExpr_77_; lean_object* v___x_78_; 
v___x_76_ = lean_st_ref_get(v_a_67_);
v_visitedExpr_77_ = lean_ctor_get(v___x_76_, 1);
lean_inc_ref(v_visitedExpr_77_);
lean_dec(v___x_76_);
lean_inc_ref(v_e_65_);
v___x_78_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_73_, v___x_74_, v_visitedExpr_77_, v_e_65_);
lean_dec_ref(v_visitedExpr_77_);
if (!lean_is_scalar(v___x_78_))
{
lean_object* v_val_104_; uint8_t v_tag_105_; 
lean_dec_ref(v_e_65_);
lean_dec_ref(v_f_64_);
v_val_104_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_val_104_);
lean_dec_ref_known(v___x_78_, 1);
v_tag_105_ = 0;
struct lean_results_1 _res = {v_val_104_, v_tag_105_};
return _res;
}
else
{
lean_object* v___x_79_; 
lean_inc(v_a_71_);
lean_inc_ref(v_a_70_);
lean_inc(v_a_69_);
lean_inc_ref(v_a_68_);
lean_inc(v_a_67_);
lean_inc_ref(v_a_66_);
lean_inc_ref(v_e_65_);
v___x_79_ = lean_apply_8(v_f_64_, v_e_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, lean_box(0));
if (lean_ptr_tag(v___x_79_) == 0)
{
lean_object* v_a_80_; lean_object* v___x_81_; lean_object* v_visitedLevel_82_; lean_object* v_visitedExpr_83_; lean_object* v_levelParams_84_; lean_object* v_nextLevelIdx_85_; lean_object* v_levelArgs_86_; lean_object* v_newLocalDecls_87_; lean_object* v_newLocalDeclsForMVars_88_; lean_object* v_newLetDecls_89_; lean_object* v_nextExprIdx_90_; lean_object* v_exprMVarArgs_91_; lean_object* v_exprFVarArgs_92_; lean_object* v_toProcess_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_103_; 
v_a_80_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_a_80_);
lean_dec_ref_known(v___x_79_, 1);
v___x_81_ = lean_st_ref_take(v_a_67_);
v_visitedLevel_82_ = lean_ctor_get(v___x_81_, 0);
v_visitedExpr_83_ = lean_ctor_get(v___x_81_, 1);
v_levelParams_84_ = lean_ctor_get(v___x_81_, 2);
v_nextLevelIdx_85_ = lean_ctor_get(v___x_81_, 3);
v_levelArgs_86_ = lean_ctor_get(v___x_81_, 4);
v_newLocalDecls_87_ = lean_ctor_get(v___x_81_, 5);
v_newLocalDeclsForMVars_88_ = lean_ctor_get(v___x_81_, 6);
v_newLetDecls_89_ = lean_ctor_get(v___x_81_, 7);
v_nextExprIdx_90_ = lean_ctor_get(v___x_81_, 8);
v_exprMVarArgs_91_ = lean_ctor_get(v___x_81_, 9);
v_exprFVarArgs_92_ = lean_ctor_get(v___x_81_, 10);
v_toProcess_93_ = lean_ctor_get(v___x_81_, 11);
v_isSharedCheck_103_ = !lean_is_exclusive(v___x_81_);
if (v_isSharedCheck_103_ == 0)
{
v___x_95_ = v___x_81_;
v_isShared_96_ = v_isSharedCheck_103_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_toProcess_93_);
lean_inc(v_exprFVarArgs_92_);
lean_inc(v_exprMVarArgs_91_);
lean_inc(v_nextExprIdx_90_);
lean_inc(v_newLetDecls_89_);
lean_inc(v_newLocalDeclsForMVars_88_);
lean_inc(v_newLocalDecls_87_);
lean_inc(v_levelArgs_86_);
lean_inc(v_nextLevelIdx_85_);
lean_inc(v_levelParams_84_);
lean_inc(v_visitedExpr_83_);
lean_inc(v_visitedLevel_82_);
lean_dec(v___x_81_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_103_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_97_; lean_object* v___x_99_; 
lean_inc(v_a_80_);
v___x_97_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_73_, v___x_74_, v_visitedExpr_83_, v_e_65_, v_a_80_);
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 1, v___x_97_);
v___x_99_ = v___x_95_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_visitedLevel_82_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v___x_97_);
lean_ctor_set(v_reuseFailAlloc_102_, 2, v_levelParams_84_);
lean_ctor_set(v_reuseFailAlloc_102_, 3, v_nextLevelIdx_85_);
lean_ctor_set(v_reuseFailAlloc_102_, 4, v_levelArgs_86_);
lean_ctor_set(v_reuseFailAlloc_102_, 5, v_newLocalDecls_87_);
lean_ctor_set(v_reuseFailAlloc_102_, 6, v_newLocalDeclsForMVars_88_);
lean_ctor_set(v_reuseFailAlloc_102_, 7, v_newLetDecls_89_);
lean_ctor_set(v_reuseFailAlloc_102_, 8, v_nextExprIdx_90_);
lean_ctor_set(v_reuseFailAlloc_102_, 9, v_exprMVarArgs_91_);
lean_ctor_set(v_reuseFailAlloc_102_, 10, v_exprFVarArgs_92_);
lean_ctor_set(v_reuseFailAlloc_102_, 11, v_toProcess_93_);
v___x_99_ = v_reuseFailAlloc_102_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v___x_100_; uint8_t v_tag_101_; 
v___x_100_ = lean_st_ref_put(v_a_67_, v___x_99_);
v_tag_101_ = 0;
struct lean_results_1 _res = {v_a_80_, v_tag_101_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_65_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_79_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_79_);
lean_dec_ref(v___x_79_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitExpr___boxed(lean_object* v_f_110_, lean_object* v_e_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_visitExpr(v_f_110_, v_e_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v_a_117_);
lean_dec_ref(v_a_116_);
lean_dec(v_a_115_);
lean_dec_ref(v_a_114_);
lean_dec(v_a_113_);
lean_dec_ref(v_a_112_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNewLevelParam___redArg(lean_object* v_u_123_, lean_object* v_a_124_){
_start:
{
lean_object* v___x_126_; lean_object* v_nextLevelIdx_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v_visitedLevel_131_; lean_object* v_visitedExpr_132_; lean_object* v_levelParams_133_; lean_object* v_nextLevelIdx_134_; lean_object* v_levelArgs_135_; lean_object* v_newLocalDecls_136_; lean_object* v_newLocalDeclsForMVars_137_; lean_object* v_newLetDecls_138_; lean_object* v_nextExprIdx_139_; lean_object* v_exprMVarArgs_140_; lean_object* v_exprFVarArgs_141_; lean_object* v_toProcess_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_156_; 
v___x_126_ = lean_st_ref_get(v_a_124_);
v_nextLevelIdx_127_ = lean_ctor_get(v___x_126_, 3);
lean_inc(v_nextLevelIdx_127_);
lean_dec(v___x_126_);
v___x_128_ = ((lean_object*)(l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1));
v___x_129_ = lean_name_append_index_after(v___x_128_, v_nextLevelIdx_127_);
v___x_130_ = lean_st_ref_take(v_a_124_);
v_visitedLevel_131_ = lean_ctor_get(v___x_130_, 0);
v_visitedExpr_132_ = lean_ctor_get(v___x_130_, 1);
v_levelParams_133_ = lean_ctor_get(v___x_130_, 2);
v_nextLevelIdx_134_ = lean_ctor_get(v___x_130_, 3);
v_levelArgs_135_ = lean_ctor_get(v___x_130_, 4);
v_newLocalDecls_136_ = lean_ctor_get(v___x_130_, 5);
v_newLocalDeclsForMVars_137_ = lean_ctor_get(v___x_130_, 6);
v_newLetDecls_138_ = lean_ctor_get(v___x_130_, 7);
v_nextExprIdx_139_ = lean_ctor_get(v___x_130_, 8);
v_exprMVarArgs_140_ = lean_ctor_get(v___x_130_, 9);
v_exprFVarArgs_141_ = lean_ctor_get(v___x_130_, 10);
v_toProcess_142_ = lean_ctor_get(v___x_130_, 11);
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_156_ == 0)
{
v___x_144_ = v___x_130_;
v_isShared_145_ = v_isSharedCheck_156_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_toProcess_142_);
lean_inc(v_exprFVarArgs_141_);
lean_inc(v_exprMVarArgs_140_);
lean_inc(v_nextExprIdx_139_);
lean_inc(v_newLetDecls_138_);
lean_inc(v_newLocalDeclsForMVars_137_);
lean_inc(v_newLocalDecls_136_);
lean_inc(v_levelArgs_135_);
lean_inc(v_nextLevelIdx_134_);
lean_inc(v_levelParams_133_);
lean_inc(v_visitedExpr_132_);
lean_inc(v_visitedLevel_131_);
lean_dec(v___x_130_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_156_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_151_; 
lean_inc(v___x_129_);
v___x_146_ = lean_array_push(v_levelParams_133_, v___x_129_);
v___x_147_ = lean_unsigned_to_nat(1u);
v___x_148_ = lean_nat_add(v_nextLevelIdx_134_, v___x_147_);
lean_dec(v_nextLevelIdx_134_);
v___x_149_ = lean_array_push(v_levelArgs_135_, v_u_123_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v___x_149_);
lean_ctor_set(v___x_144_, 3, v___x_148_);
lean_ctor_set(v___x_144_, 2, v___x_146_);
v___x_151_ = v___x_144_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_visitedLevel_131_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_visitedExpr_132_);
lean_ctor_set(v_reuseFailAlloc_155_, 2, v___x_146_);
lean_ctor_set(v_reuseFailAlloc_155_, 3, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_155_, 4, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_155_, 5, v_newLocalDecls_136_);
lean_ctor_set(v_reuseFailAlloc_155_, 6, v_newLocalDeclsForMVars_137_);
lean_ctor_set(v_reuseFailAlloc_155_, 7, v_newLetDecls_138_);
lean_ctor_set(v_reuseFailAlloc_155_, 8, v_nextExprIdx_139_);
lean_ctor_set(v_reuseFailAlloc_155_, 9, v_exprMVarArgs_140_);
lean_ctor_set(v_reuseFailAlloc_155_, 10, v_exprFVarArgs_141_);
lean_ctor_set(v_reuseFailAlloc_155_, 11, v_toProcess_142_);
v___x_151_ = v_reuseFailAlloc_155_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v_tag_154_; 
v___x_152_ = lean_st_ref_put(v_a_124_, v___x_151_);
v___x_153_ = l_Lean_mkLevelParam(v___x_129_);
v_tag_154_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_154_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___boxed(lean_object* v_u_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkNewLevelParam___redArg(v_u_157_, v_a_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v_a_158_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNewLevelParam(lean_object* v_u_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
return l_Lean_Meta_Closure_mkNewLevelParam___redArg(v_u_161_, v_a_163_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___boxed(lean_object* v_u_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkNewLevelParam(v_u_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_collectLevelAux_spec__0(lean_object* v_msg_180_){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_181_ = lean_box(0);
v___x_182_ = lean_panic_fn_borrowed(v___x_181_, v_msg_180_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(lean_object* v_a_183_, lean_object* v_x_184_){
_start:
{
if (!lean_is_scalar(v_x_184_))
{
lean_object* v_key_186_; lean_object* v_value_187_; lean_object* v_tail_188_; uint8_t v___x_189_; 
v_key_186_ = lean_ctor_get(v_x_184_, 0);
v_value_187_ = lean_ctor_get(v_x_184_, 1);
v_tail_188_ = lean_ctor_get(v_x_184_, 2);
v___x_189_ = lean_level_eq(v_key_186_, v_a_183_);
if (v___x_189_ == 0)
{
v_x_184_ = v_tail_188_;
goto _start;
}
else
{
lean_object* v___x_191_; 
lean_inc(v_value_187_);
v___x_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_191_, 0, v_value_187_);
return v___x_191_;
}
}
else
{
lean_object* v___x_185_; 
v___x_185_ = lean_box(0);
return v___x_185_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg___boxed(lean_object* v_a_192_, lean_object* v_x_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(v_a_192_, v_x_193_);
lean_dec(v_x_193_);
lean_dec(v_a_192_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(lean_object* v_m_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_buckets_197_; lean_object* v___x_198_; uint64_t v___x_199_; uint64_t v___x_200_; uint64_t v___x_201_; uint64_t v_fold_202_; uint64_t v___x_203_; uint64_t v___x_204_; uint64_t v___x_205_; size_t v___x_206_; size_t v___x_207_; size_t v___x_208_; size_t v___x_209_; size_t v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v_buckets_197_ = lean_ctor_get(v_m_195_, 1);
v___x_198_ = lean_array_get_size(v_buckets_197_);
v___x_199_ = l_Lean_Level_hash(v_a_196_);
v___x_200_ = 32ULL;
v___x_201_ = lean_uint64_shift_right(v___x_199_, v___x_200_);
v_fold_202_ = lean_uint64_xor(v___x_199_, v___x_201_);
v___x_203_ = 16ULL;
v___x_204_ = lean_uint64_shift_right(v_fold_202_, v___x_203_);
v___x_205_ = lean_uint64_xor(v_fold_202_, v___x_204_);
v___x_206_ = lean_uint64_to_usize(v___x_205_);
v___x_207_ = lean_usize_of_nat(v___x_198_);
v___x_208_ = ((size_t)1ULL);
v___x_209_ = lean_usize_sub(v___x_207_, v___x_208_);
v___x_210_ = lean_usize_land(v___x_206_, v___x_209_);
v___x_211_ = lean_array_uget_borrowed(v_buckets_197_, v___x_210_);
v___x_212_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(v_a_196_, v___x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg___boxed(lean_object* v_m_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_m_213_, v_a_214_);
lean_dec(v_a_214_);
lean_dec_ref(v_m_213_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_x_216_, lean_object* v_x_217_){
_start:
{
if (!lean_is_scalar(v_x_217_))
{
lean_object* v_key_218_; lean_object* v_value_219_; lean_object* v_tail_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_243_; 
v_key_218_ = lean_ctor_get(v_x_217_, 0);
v_value_219_ = lean_ctor_get(v_x_217_, 1);
v_tail_220_ = lean_ctor_get(v_x_217_, 2);
v_isSharedCheck_243_ = !lean_is_exclusive(v_x_217_);
if (v_isSharedCheck_243_ == 0)
{
v___x_222_ = v_x_217_;
v_isShared_223_ = v_isSharedCheck_243_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_tail_220_);
lean_inc(v_value_219_);
lean_inc(v_key_218_);
lean_dec(v_x_217_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_243_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; uint64_t v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v_fold_228_; uint64_t v___x_229_; uint64_t v___x_230_; uint64_t v___x_231_; size_t v___x_232_; size_t v___x_233_; size_t v___x_234_; size_t v___x_235_; size_t v___x_236_; lean_object* v___x_237_; lean_object* v___x_239_; 
v___x_224_ = lean_array_get_size(v_x_216_);
v___x_225_ = l_Lean_Level_hash(v_key_218_);
v___x_226_ = 32ULL;
v___x_227_ = lean_uint64_shift_right(v___x_225_, v___x_226_);
v_fold_228_ = lean_uint64_xor(v___x_225_, v___x_227_);
v___x_229_ = 16ULL;
v___x_230_ = lean_uint64_shift_right(v_fold_228_, v___x_229_);
v___x_231_ = lean_uint64_xor(v_fold_228_, v___x_230_);
v___x_232_ = lean_uint64_to_usize(v___x_231_);
v___x_233_ = lean_usize_of_nat(v___x_224_);
v___x_234_ = ((size_t)1ULL);
v___x_235_ = lean_usize_sub(v___x_233_, v___x_234_);
v___x_236_ = lean_usize_land(v___x_232_, v___x_235_);
v___x_237_ = lean_array_uget_borrowed(v_x_216_, v___x_236_);
lean_inc(v___x_237_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 2, v___x_237_);
v___x_239_ = v___x_222_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_key_218_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_value_219_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v___x_237_);
v___x_239_ = v_reuseFailAlloc_242_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
lean_object* v___x_240_; 
v___x_240_ = lean_array_uset(v_x_216_, v___x_236_, v___x_239_);
v_x_216_ = v___x_240_;
v_x_217_ = v_tail_220_;
goto _start;
}
}
}
else
{
return v_x_216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(lean_object* v_i_244_, lean_object* v_source_245_, lean_object* v_target_246_){
_start:
{
lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_247_ = lean_array_get_size(v_source_245_);
v___x_248_ = lean_nat_dec_lt(v_i_244_, v___x_247_);
if (v___x_248_ == 0)
{
lean_dec_ref(v_source_245_);
lean_dec(v_i_244_);
return v_target_246_;
}
else
{
lean_object* v_xs_249_; lean_object* v_es_250_; lean_object* v___x_251_; lean_object* v_source_252_; lean_object* v_target_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v_xs_249_ = lean_ensure_exclusive_array(v_source_245_);
v_es_250_ = lean_array_fget_borrowed(v_xs_249_, v_i_244_);
v___x_251_ = lean_box(0);
v_source_252_ = lean_array_fset_exclusive_no_dec(v_xs_249_, v_i_244_, v___x_251_);
v_target_253_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(v_target_246_, v_es_250_);
v___x_254_ = lean_unsigned_to_nat(1u);
v___x_255_ = lean_nat_add(v_i_244_, v___x_254_);
lean_dec(v_i_244_);
v_i_244_ = v___x_255_;
v_source_245_ = v_source_252_;
v_target_246_ = v_target_253_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(lean_object* v_data_257_){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v_nbuckets_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_258_ = lean_array_get_size(v_data_257_);
v___x_259_ = lean_unsigned_to_nat(2u);
v_nbuckets_260_ = lean_nat_mul(v___x_258_, v___x_259_);
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = lean_box(0);
v___x_263_ = lean_mk_array(v_nbuckets_260_, v___x_262_);
v___x_264_ = lean_array_propagate_mark(v_data_257_, v___x_263_);
v___x_265_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(v___x_261_, v_data_257_, v___x_264_);
return v___x_265_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(lean_object* v_a_266_, lean_object* v_x_267_){
_start:
{
if (!lean_is_scalar(v_x_267_))
{
lean_object* v_key_269_; lean_object* v_tail_270_; uint8_t v___x_271_; 
v_key_269_ = lean_ctor_get(v_x_267_, 0);
v_tail_270_ = lean_ctor_get(v_x_267_, 2);
v___x_271_ = lean_level_eq(v_key_269_, v_a_266_);
if (v___x_271_ == 0)
{
v_x_267_ = v_tail_270_;
goto _start;
}
else
{
return v___x_271_;
}
}
else
{
uint8_t v___x_268_; 
v___x_268_ = 0;
return v___x_268_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg___boxed(lean_object* v_a_273_, lean_object* v_x_274_){
_start:
{
uint8_t v_res_275_; lean_object* v_r_276_; 
v_res_275_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(v_a_273_, v_x_274_);
lean_dec(v_x_274_);
lean_dec(v_a_273_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(lean_object* v_a_277_, lean_object* v_b_278_, lean_object* v_x_279_){
_start:
{
if (!lean_is_scalar(v_x_279_))
{
lean_object* v_key_280_; lean_object* v_value_281_; lean_object* v_tail_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_294_; 
v_key_280_ = lean_ctor_get(v_x_279_, 0);
v_value_281_ = lean_ctor_get(v_x_279_, 1);
v_tail_282_ = lean_ctor_get(v_x_279_, 2);
v_isSharedCheck_294_ = !lean_is_exclusive(v_x_279_);
if (v_isSharedCheck_294_ == 0)
{
v___x_284_ = v_x_279_;
v_isShared_285_ = v_isSharedCheck_294_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_tail_282_);
lean_inc(v_value_281_);
lean_inc(v_key_280_);
lean_dec(v_x_279_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_294_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
uint8_t v___x_286_; 
v___x_286_ = lean_level_eq(v_key_280_, v_a_277_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(v_a_277_, v_b_278_, v_tail_282_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 2, v___x_287_);
v___x_289_ = v___x_284_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_key_280_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_value_281_);
lean_ctor_set(v_reuseFailAlloc_290_, 2, v___x_287_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
else
{
lean_object* v___x_292_; 
lean_dec(v_value_281_);
lean_dec(v_key_280_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 1, v_b_278_);
lean_ctor_set(v___x_284_, 0, v_a_277_);
v___x_292_ = v___x_284_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_a_277_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_b_278_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_tail_282_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
else
{
lean_dec(v_b_278_);
lean_dec(v_a_277_);
return v_x_279_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(lean_object* v_m_295_, lean_object* v_a_296_, lean_object* v_b_297_){
_start:
{
lean_object* v_size_298_; lean_object* v_buckets_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_342_; 
v_size_298_ = lean_ctor_get(v_m_295_, 0);
v_buckets_299_ = lean_ctor_get(v_m_295_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_m_295_);
if (v_isSharedCheck_342_ == 0)
{
v___x_301_ = v_m_295_;
v_isShared_302_ = v_isSharedCheck_342_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_buckets_299_);
lean_inc(v_size_298_);
lean_dec(v_m_295_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_342_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v_fold_307_; uint64_t v___x_308_; uint64_t v___x_309_; uint64_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; lean_object* v_bkt_316_; uint8_t v___x_317_; 
v___x_303_ = lean_array_get_size(v_buckets_299_);
v___x_304_ = l_Lean_Level_hash(v_a_296_);
v___x_305_ = 32ULL;
v___x_306_ = lean_uint64_shift_right(v___x_304_, v___x_305_);
v_fold_307_ = lean_uint64_xor(v___x_304_, v___x_306_);
v___x_308_ = 16ULL;
v___x_309_ = lean_uint64_shift_right(v_fold_307_, v___x_308_);
v___x_310_ = lean_uint64_xor(v_fold_307_, v___x_309_);
v___x_311_ = lean_uint64_to_usize(v___x_310_);
v___x_312_ = lean_usize_of_nat(v___x_303_);
v___x_313_ = ((size_t)1ULL);
v___x_314_ = lean_usize_sub(v___x_312_, v___x_313_);
v___x_315_ = lean_usize_land(v___x_311_, v___x_314_);
v_bkt_316_ = lean_array_uget_borrowed(v_buckets_299_, v___x_315_);
v___x_317_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(v_a_296_, v_bkt_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; lean_object* v_size_x27_319_; lean_object* v___x_320_; lean_object* v_buckets_x27_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_318_ = lean_unsigned_to_nat(1u);
v_size_x27_319_ = lean_nat_add(v_size_298_, v___x_318_);
lean_dec(v_size_298_);
lean_inc(v_bkt_316_);
v___x_320_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_320_, 0, v_a_296_);
lean_ctor_set(v___x_320_, 1, v_b_297_);
lean_ctor_set(v___x_320_, 2, v_bkt_316_);
v_buckets_x27_321_ = lean_array_uset(v_buckets_299_, v___x_315_, v___x_320_);
v___x_322_ = lean_unsigned_to_nat(4u);
v___x_323_ = lean_nat_mul(v_size_x27_319_, v___x_322_);
v___x_324_ = lean_unsigned_to_nat(3u);
v___x_325_ = lean_nat_div(v___x_323_, v___x_324_);
lean_dec(v___x_323_);
v___x_326_ = lean_array_get_size(v_buckets_x27_321_);
v___x_327_ = lean_nat_dec_le(v___x_325_, v___x_326_);
lean_dec(v___x_325_);
if (v___x_327_ == 0)
{
lean_object* v_val_328_; lean_object* v___x_330_; 
v_val_328_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(v_buckets_x27_321_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 1, v_val_328_);
lean_ctor_set(v___x_301_, 0, v_size_x27_319_);
v___x_330_ = v___x_301_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_size_x27_319_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_val_328_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
return v___x_330_;
}
}
else
{
lean_object* v___x_333_; 
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 1, v_buckets_x27_321_);
lean_ctor_set(v___x_301_, 0, v_size_x27_319_);
v___x_333_ = v___x_301_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_size_x27_319_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_buckets_x27_321_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
else
{
lean_object* v___x_335_; lean_object* v_buckets_x27_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_340_; 
lean_inc(v_bkt_316_);
v___x_335_ = lean_box(0);
v_buckets_x27_336_ = lean_array_uset(v_buckets_299_, v___x_315_, v___x_335_);
v___x_337_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(v_a_296_, v_b_297_, v_bkt_316_);
v___x_338_ = lean_array_uset(v_buckets_x27_336_, v___x_315_, v___x_337_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 1, v___x_338_);
v___x_340_ = v___x_301_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_size_298_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___x_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevelAux___redArg(lean_object* v_x_343_, lean_object* v_a_344_){
_start:
{
switch(lean_obj_tag(v_x_343_))
{
case 0:
{
uint8_t v_tag_346_; 
v_tag_346_ = 0;
struct lean_results_1 _res = {v_x_343_, v_tag_346_};
return _res;
}
case 1:
{
lean_object* v_a_347_; lean_object* v_a_349_; uint8_t v___x_385_; 
v_a_347_ = lean_ctor_get(v_x_343_, 0);
v___x_385_ = l_Lean_Level_hasMVar(v_a_347_);
if (v___x_385_ == 0)
{
uint8_t v___x_386_; 
v___x_386_ = l_Lean_Level_hasParam(v_a_347_);
if (v___x_386_ == 0)
{
lean_inc(v_a_347_);
v_a_349_ = v_a_347_;
goto v___jp_348_;
}
else
{
goto v___jp_356_;
}
}
else
{
goto v___jp_356_;
}
v___jp_348_:
{
size_t v___x_350_; size_t v___x_351_; uint8_t v___x_352_; 
v___x_350_ = lean_ptr_addr(v_a_347_);
v___x_351_ = lean_ptr_addr(v_a_349_);
v___x_352_ = lean_usize_dec_eq(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; uint8_t v_tag_354_; 
lean_dec_ref_known(v_x_343_, 1);
v___x_353_ = l_Lean_Level_succ___override(v_a_349_);
v_tag_354_ = 0;
struct lean_results_1 _res = {v___x_353_, v_tag_354_};
return _res;
}
else
{
uint8_t v_tag_355_; 
lean_dec(v_a_349_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v_x_343_, v_tag_355_};
return _res;
}
}
v___jp_356_:
{
lean_object* v___x_357_; lean_object* v_visitedLevel_358_; lean_object* v___x_359_; 
v___x_357_ = lean_st_ref_get(v_a_344_);
v_visitedLevel_358_ = lean_ctor_get(v___x_357_, 0);
lean_inc_ref(v_visitedLevel_358_);
lean_dec(v___x_357_);
v___x_359_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_358_, v_a_347_);
lean_dec_ref(v_visitedLevel_358_);
if (!lean_is_scalar(v___x_359_))
{
lean_object* v_val_384_; 
v_val_384_ = lean_ctor_get(v___x_359_, 0);
lean_inc(v_val_384_);
lean_dec_ref_known(v___x_359_, 1);
v_a_349_ = v_val_384_;
goto v___jp_348_;
}
else
{
lean_object* v___y_360_; uint8_t v___y_361_; 
lean_inc(v_a_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_347_, v_a_344_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v___x_362_; lean_object* v_visitedLevel_363_; lean_object* v_visitedExpr_364_; lean_object* v_levelParams_365_; lean_object* v_nextLevelIdx_366_; lean_object* v_levelArgs_367_; lean_object* v_newLocalDecls_368_; lean_object* v_newLocalDeclsForMVars_369_; lean_object* v_newLetDecls_370_; lean_object* v_nextExprIdx_371_; lean_object* v_exprMVarArgs_372_; lean_object* v_exprFVarArgs_373_; lean_object* v_toProcess_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_383_; 
v___x_362_ = lean_st_ref_take(v_a_344_);
v_visitedLevel_363_ = lean_ctor_get(v___x_362_, 0);
v_visitedExpr_364_ = lean_ctor_get(v___x_362_, 1);
v_levelParams_365_ = lean_ctor_get(v___x_362_, 2);
v_nextLevelIdx_366_ = lean_ctor_get(v___x_362_, 3);
v_levelArgs_367_ = lean_ctor_get(v___x_362_, 4);
v_newLocalDecls_368_ = lean_ctor_get(v___x_362_, 5);
v_newLocalDeclsForMVars_369_ = lean_ctor_get(v___x_362_, 6);
v_newLetDecls_370_ = lean_ctor_get(v___x_362_, 7);
v_nextExprIdx_371_ = lean_ctor_get(v___x_362_, 8);
v_exprMVarArgs_372_ = lean_ctor_get(v___x_362_, 9);
v_exprFVarArgs_373_ = lean_ctor_get(v___x_362_, 10);
v_toProcess_374_ = lean_ctor_get(v___x_362_, 11);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_362_);
if (v_isSharedCheck_383_ == 0)
{
v___x_376_ = v___x_362_;
v_isShared_377_ = v_isSharedCheck_383_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_toProcess_374_);
lean_inc(v_exprFVarArgs_373_);
lean_inc(v_exprMVarArgs_372_);
lean_inc(v_nextExprIdx_371_);
lean_inc(v_newLetDecls_370_);
lean_inc(v_newLocalDeclsForMVars_369_);
lean_inc(v_newLocalDecls_368_);
lean_inc(v_levelArgs_367_);
lean_inc(v_nextLevelIdx_366_);
lean_inc(v_levelParams_365_);
lean_inc(v_visitedExpr_364_);
lean_inc(v_visitedLevel_363_);
lean_dec(v___x_362_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_383_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_378_; lean_object* v___x_380_; 
lean_inc(v___y_360_);
lean_inc(v_a_347_);
v___x_378_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_363_, v_a_347_, v___y_360_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 0, v___x_378_);
v___x_380_ = v___x_376_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_378_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_visitedExpr_364_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_levelParams_365_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v_nextLevelIdx_366_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v_levelArgs_367_);
lean_ctor_set(v_reuseFailAlloc_382_, 5, v_newLocalDecls_368_);
lean_ctor_set(v_reuseFailAlloc_382_, 6, v_newLocalDeclsForMVars_369_);
lean_ctor_set(v_reuseFailAlloc_382_, 7, v_newLetDecls_370_);
lean_ctor_set(v_reuseFailAlloc_382_, 8, v_nextExprIdx_371_);
lean_ctor_set(v_reuseFailAlloc_382_, 9, v_exprMVarArgs_372_);
lean_ctor_set(v_reuseFailAlloc_382_, 10, v_exprFVarArgs_373_);
lean_ctor_set(v_reuseFailAlloc_382_, 11, v_toProcess_374_);
v___x_380_ = v_reuseFailAlloc_382_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
lean_object* v___x_381_; 
v___x_381_ = lean_st_ref_put(v_a_344_, v___x_380_);
v_a_349_ = v___y_360_;
goto v___jp_348_;
}
}
}
else
{
lean_dec_ref_known(v_x_343_, 1);
struct lean_results_1 _res = {v___y_360_, v___y_361_};
return _res;
}
}
}
}
case 2:
{
lean_object* v_a_387_; lean_object* v_a_388_; lean_object* v___y_390_; lean_object* v_a_391_; lean_object* v___y_405_; lean_object* v_a_435_; uint8_t v___x_467_; 
v_a_387_ = lean_ctor_get(v_x_343_, 0);
v_a_388_ = lean_ctor_get(v_x_343_, 1);
v___x_467_ = l_Lean_Level_hasMVar(v_a_387_);
if (v___x_467_ == 0)
{
uint8_t v___x_468_; 
v___x_468_ = l_Lean_Level_hasParam(v_a_387_);
if (v___x_468_ == 0)
{
lean_inc(v_a_387_);
v_a_435_ = v_a_387_;
goto v___jp_434_;
}
else
{
goto v___jp_438_;
}
}
else
{
goto v___jp_438_;
}
v___jp_389_:
{
size_t v___x_392_; size_t v___x_393_; uint8_t v___x_394_; 
v___x_392_ = lean_ptr_addr(v_a_387_);
v___x_393_ = lean_ptr_addr(v___y_390_);
v___x_394_ = lean_usize_dec_eq(v___x_392_, v___x_393_);
if (v___x_394_ == 0)
{
lean_object* v___x_395_; uint8_t v_tag_396_; 
lean_dec_ref_known(v_x_343_, 2);
v___x_395_ = l_Lean_mkLevelMax_x27(v___y_390_, v_a_391_);
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
else
{
size_t v___x_397_; size_t v___x_398_; uint8_t v___x_399_; 
v___x_397_ = lean_ptr_addr(v_a_388_);
v___x_398_ = lean_ptr_addr(v_a_391_);
v___x_399_ = lean_usize_dec_eq(v___x_397_, v___x_398_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; uint8_t v_tag_401_; 
lean_dec_ref_known(v_x_343_, 2);
v___x_400_ = l_Lean_mkLevelMax_x27(v___y_390_, v_a_391_);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
else
{
lean_object* v___x_402_; uint8_t v_tag_403_; 
v___x_402_ = l_Lean_simpLevelMax_x27(v___y_390_, v_a_391_, v_x_343_);
lean_dec_ref_known(v_x_343_, 2);
lean_dec(v_a_391_);
lean_dec(v___y_390_);
v_tag_403_ = 0;
struct lean_results_1 _res = {v___x_402_, v_tag_403_};
return _res;
}
}
}
v___jp_404_:
{
lean_object* v___x_406_; lean_object* v_visitedLevel_407_; lean_object* v___x_408_; 
v___x_406_ = lean_st_ref_get(v_a_344_);
v_visitedLevel_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc_ref(v_visitedLevel_407_);
lean_dec(v___x_406_);
v___x_408_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_407_, v_a_388_);
lean_dec_ref(v_visitedLevel_407_);
if (!lean_is_scalar(v___x_408_))
{
lean_object* v_val_433_; 
v_val_433_ = lean_ctor_get(v___x_408_, 0);
lean_inc(v_val_433_);
lean_dec_ref_known(v___x_408_, 1);
v___y_390_ = v___y_405_;
v_a_391_ = v_val_433_;
goto v___jp_389_;
}
else
{
lean_object* v___y_409_; uint8_t v___y_410_; 
lean_inc(v_a_388_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_388_, v_a_344_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___x_411_; lean_object* v_visitedLevel_412_; lean_object* v_visitedExpr_413_; lean_object* v_levelParams_414_; lean_object* v_nextLevelIdx_415_; lean_object* v_levelArgs_416_; lean_object* v_newLocalDecls_417_; lean_object* v_newLocalDeclsForMVars_418_; lean_object* v_newLetDecls_419_; lean_object* v_nextExprIdx_420_; lean_object* v_exprMVarArgs_421_; lean_object* v_exprFVarArgs_422_; lean_object* v_toProcess_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_432_; 
v___x_411_ = lean_st_ref_take(v_a_344_);
v_visitedLevel_412_ = lean_ctor_get(v___x_411_, 0);
v_visitedExpr_413_ = lean_ctor_get(v___x_411_, 1);
v_levelParams_414_ = lean_ctor_get(v___x_411_, 2);
v_nextLevelIdx_415_ = lean_ctor_get(v___x_411_, 3);
v_levelArgs_416_ = lean_ctor_get(v___x_411_, 4);
v_newLocalDecls_417_ = lean_ctor_get(v___x_411_, 5);
v_newLocalDeclsForMVars_418_ = lean_ctor_get(v___x_411_, 6);
v_newLetDecls_419_ = lean_ctor_get(v___x_411_, 7);
v_nextExprIdx_420_ = lean_ctor_get(v___x_411_, 8);
v_exprMVarArgs_421_ = lean_ctor_get(v___x_411_, 9);
v_exprFVarArgs_422_ = lean_ctor_get(v___x_411_, 10);
v_toProcess_423_ = lean_ctor_get(v___x_411_, 11);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_432_ == 0)
{
v___x_425_ = v___x_411_;
v_isShared_426_ = v_isSharedCheck_432_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_toProcess_423_);
lean_inc(v_exprFVarArgs_422_);
lean_inc(v_exprMVarArgs_421_);
lean_inc(v_nextExprIdx_420_);
lean_inc(v_newLetDecls_419_);
lean_inc(v_newLocalDeclsForMVars_418_);
lean_inc(v_newLocalDecls_417_);
lean_inc(v_levelArgs_416_);
lean_inc(v_nextLevelIdx_415_);
lean_inc(v_levelParams_414_);
lean_inc(v_visitedExpr_413_);
lean_inc(v_visitedLevel_412_);
lean_dec(v___x_411_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_432_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_427_; lean_object* v___x_429_; 
lean_inc(v___y_409_);
lean_inc(v_a_388_);
v___x_427_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_412_, v_a_388_, v___y_409_);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 0, v___x_427_);
v___x_429_ = v___x_425_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_visitedExpr_413_);
lean_ctor_set(v_reuseFailAlloc_431_, 2, v_levelParams_414_);
lean_ctor_set(v_reuseFailAlloc_431_, 3, v_nextLevelIdx_415_);
lean_ctor_set(v_reuseFailAlloc_431_, 4, v_levelArgs_416_);
lean_ctor_set(v_reuseFailAlloc_431_, 5, v_newLocalDecls_417_);
lean_ctor_set(v_reuseFailAlloc_431_, 6, v_newLocalDeclsForMVars_418_);
lean_ctor_set(v_reuseFailAlloc_431_, 7, v_newLetDecls_419_);
lean_ctor_set(v_reuseFailAlloc_431_, 8, v_nextExprIdx_420_);
lean_ctor_set(v_reuseFailAlloc_431_, 9, v_exprMVarArgs_421_);
lean_ctor_set(v_reuseFailAlloc_431_, 10, v_exprFVarArgs_422_);
lean_ctor_set(v_reuseFailAlloc_431_, 11, v_toProcess_423_);
v___x_429_ = v_reuseFailAlloc_431_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
lean_object* v___x_430_; 
v___x_430_ = lean_st_ref_put(v_a_344_, v___x_429_);
v___y_390_ = v___y_405_;
v_a_391_ = v___y_409_;
goto v___jp_389_;
}
}
}
else
{
lean_dec(v___y_405_);
lean_dec_ref_known(v_x_343_, 2);
struct lean_results_1 _res = {v___y_409_, v___y_410_};
return _res;
}
}
}
v___jp_434_:
{
uint8_t v___x_436_; 
v___x_436_ = l_Lean_Level_hasMVar(v_a_388_);
if (v___x_436_ == 0)
{
uint8_t v___x_437_; 
v___x_437_ = l_Lean_Level_hasParam(v_a_388_);
if (v___x_437_ == 0)
{
lean_inc(v_a_388_);
v___y_390_ = v_a_435_;
v_a_391_ = v_a_388_;
goto v___jp_389_;
}
else
{
v___y_405_ = v_a_435_;
goto v___jp_404_;
}
}
else
{
v___y_405_ = v_a_435_;
goto v___jp_404_;
}
}
v___jp_438_:
{
lean_object* v___x_439_; lean_object* v_visitedLevel_440_; lean_object* v___x_441_; 
v___x_439_ = lean_st_ref_get(v_a_344_);
v_visitedLevel_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc_ref(v_visitedLevel_440_);
lean_dec(v___x_439_);
v___x_441_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_440_, v_a_387_);
lean_dec_ref(v_visitedLevel_440_);
if (!lean_is_scalar(v___x_441_))
{
lean_object* v_val_466_; 
v_val_466_ = lean_ctor_get(v___x_441_, 0);
lean_inc(v_val_466_);
lean_dec_ref_known(v___x_441_, 1);
v_a_435_ = v_val_466_;
goto v___jp_434_;
}
else
{
lean_object* v___y_442_; uint8_t v___y_443_; 
lean_inc(v_a_387_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_387_, v_a_344_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___x_444_; lean_object* v_visitedLevel_445_; lean_object* v_visitedExpr_446_; lean_object* v_levelParams_447_; lean_object* v_nextLevelIdx_448_; lean_object* v_levelArgs_449_; lean_object* v_newLocalDecls_450_; lean_object* v_newLocalDeclsForMVars_451_; lean_object* v_newLetDecls_452_; lean_object* v_nextExprIdx_453_; lean_object* v_exprMVarArgs_454_; lean_object* v_exprFVarArgs_455_; lean_object* v_toProcess_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_465_; 
v___x_444_ = lean_st_ref_take(v_a_344_);
v_visitedLevel_445_ = lean_ctor_get(v___x_444_, 0);
v_visitedExpr_446_ = lean_ctor_get(v___x_444_, 1);
v_levelParams_447_ = lean_ctor_get(v___x_444_, 2);
v_nextLevelIdx_448_ = lean_ctor_get(v___x_444_, 3);
v_levelArgs_449_ = lean_ctor_get(v___x_444_, 4);
v_newLocalDecls_450_ = lean_ctor_get(v___x_444_, 5);
v_newLocalDeclsForMVars_451_ = lean_ctor_get(v___x_444_, 6);
v_newLetDecls_452_ = lean_ctor_get(v___x_444_, 7);
v_nextExprIdx_453_ = lean_ctor_get(v___x_444_, 8);
v_exprMVarArgs_454_ = lean_ctor_get(v___x_444_, 9);
v_exprFVarArgs_455_ = lean_ctor_get(v___x_444_, 10);
v_toProcess_456_ = lean_ctor_get(v___x_444_, 11);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_465_ == 0)
{
v___x_458_ = v___x_444_;
v_isShared_459_ = v_isSharedCheck_465_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_toProcess_456_);
lean_inc(v_exprFVarArgs_455_);
lean_inc(v_exprMVarArgs_454_);
lean_inc(v_nextExprIdx_453_);
lean_inc(v_newLetDecls_452_);
lean_inc(v_newLocalDeclsForMVars_451_);
lean_inc(v_newLocalDecls_450_);
lean_inc(v_levelArgs_449_);
lean_inc(v_nextLevelIdx_448_);
lean_inc(v_levelParams_447_);
lean_inc(v_visitedExpr_446_);
lean_inc(v_visitedLevel_445_);
lean_dec(v___x_444_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_465_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_460_; lean_object* v___x_462_; 
lean_inc(v___y_442_);
lean_inc(v_a_387_);
v___x_460_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_445_, v_a_387_, v___y_442_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v___x_460_);
v___x_462_ = v___x_458_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_460_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_visitedExpr_446_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_levelParams_447_);
lean_ctor_set(v_reuseFailAlloc_464_, 3, v_nextLevelIdx_448_);
lean_ctor_set(v_reuseFailAlloc_464_, 4, v_levelArgs_449_);
lean_ctor_set(v_reuseFailAlloc_464_, 5, v_newLocalDecls_450_);
lean_ctor_set(v_reuseFailAlloc_464_, 6, v_newLocalDeclsForMVars_451_);
lean_ctor_set(v_reuseFailAlloc_464_, 7, v_newLetDecls_452_);
lean_ctor_set(v_reuseFailAlloc_464_, 8, v_nextExprIdx_453_);
lean_ctor_set(v_reuseFailAlloc_464_, 9, v_exprMVarArgs_454_);
lean_ctor_set(v_reuseFailAlloc_464_, 10, v_exprFVarArgs_455_);
lean_ctor_set(v_reuseFailAlloc_464_, 11, v_toProcess_456_);
v___x_462_ = v_reuseFailAlloc_464_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
lean_object* v___x_463_; 
v___x_463_ = lean_st_ref_put(v_a_344_, v___x_462_);
v_a_435_ = v___y_442_;
goto v___jp_434_;
}
}
}
else
{
lean_dec_ref_known(v_x_343_, 2);
struct lean_results_1 _res = {v___y_442_, v___y_443_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_a_469_; lean_object* v_a_470_; lean_object* v___y_472_; lean_object* v_a_473_; lean_object* v___y_487_; lean_object* v_a_517_; uint8_t v___x_549_; 
v_a_469_ = lean_ctor_get(v_x_343_, 0);
v_a_470_ = lean_ctor_get(v_x_343_, 1);
v___x_549_ = l_Lean_Level_hasMVar(v_a_469_);
if (v___x_549_ == 0)
{
uint8_t v___x_550_; 
v___x_550_ = l_Lean_Level_hasParam(v_a_469_);
if (v___x_550_ == 0)
{
lean_inc(v_a_469_);
v_a_517_ = v_a_469_;
goto v___jp_516_;
}
else
{
goto v___jp_520_;
}
}
else
{
goto v___jp_520_;
}
v___jp_471_:
{
size_t v___x_474_; size_t v___x_475_; uint8_t v___x_476_; 
v___x_474_ = lean_ptr_addr(v_a_469_);
v___x_475_ = lean_ptr_addr(v___y_472_);
v___x_476_ = lean_usize_dec_eq(v___x_474_, v___x_475_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; uint8_t v_tag_478_; 
lean_dec_ref_known(v_x_343_, 2);
v___x_477_ = l_Lean_mkLevelIMax_x27(v___y_472_, v_a_473_);
v_tag_478_ = 0;
struct lean_results_1 _res = {v___x_477_, v_tag_478_};
return _res;
}
else
{
size_t v___x_479_; size_t v___x_480_; uint8_t v___x_481_; 
v___x_479_ = lean_ptr_addr(v_a_470_);
v___x_480_ = lean_ptr_addr(v_a_473_);
v___x_481_ = lean_usize_dec_eq(v___x_479_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; uint8_t v_tag_483_; 
lean_dec_ref_known(v_x_343_, 2);
v___x_482_ = l_Lean_mkLevelIMax_x27(v___y_472_, v_a_473_);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_483_};
return _res;
}
else
{
lean_object* v___x_484_; uint8_t v_tag_485_; 
v___x_484_ = l_Lean_simpLevelIMax_x27(v___y_472_, v_a_473_, v_x_343_);
lean_dec_ref_known(v_x_343_, 2);
v_tag_485_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_485_};
return _res;
}
}
}
v___jp_486_:
{
lean_object* v___x_488_; lean_object* v_visitedLevel_489_; lean_object* v___x_490_; 
v___x_488_ = lean_st_ref_get(v_a_344_);
v_visitedLevel_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc_ref(v_visitedLevel_489_);
lean_dec(v___x_488_);
v___x_490_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_489_, v_a_470_);
lean_dec_ref(v_visitedLevel_489_);
if (!lean_is_scalar(v___x_490_))
{
lean_object* v_val_515_; 
v_val_515_ = lean_ctor_get(v___x_490_, 0);
lean_inc(v_val_515_);
lean_dec_ref_known(v___x_490_, 1);
v___y_472_ = v___y_487_;
v_a_473_ = v_val_515_;
goto v___jp_471_;
}
else
{
lean_object* v___y_491_; uint8_t v___y_492_; 
lean_inc(v_a_470_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_470_, v_a_344_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
lean_object* v___x_493_; lean_object* v_visitedLevel_494_; lean_object* v_visitedExpr_495_; lean_object* v_levelParams_496_; lean_object* v_nextLevelIdx_497_; lean_object* v_levelArgs_498_; lean_object* v_newLocalDecls_499_; lean_object* v_newLocalDeclsForMVars_500_; lean_object* v_newLetDecls_501_; lean_object* v_nextExprIdx_502_; lean_object* v_exprMVarArgs_503_; lean_object* v_exprFVarArgs_504_; lean_object* v_toProcess_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_514_; 
v___x_493_ = lean_st_ref_take(v_a_344_);
v_visitedLevel_494_ = lean_ctor_get(v___x_493_, 0);
v_visitedExpr_495_ = lean_ctor_get(v___x_493_, 1);
v_levelParams_496_ = lean_ctor_get(v___x_493_, 2);
v_nextLevelIdx_497_ = lean_ctor_get(v___x_493_, 3);
v_levelArgs_498_ = lean_ctor_get(v___x_493_, 4);
v_newLocalDecls_499_ = lean_ctor_get(v___x_493_, 5);
v_newLocalDeclsForMVars_500_ = lean_ctor_get(v___x_493_, 6);
v_newLetDecls_501_ = lean_ctor_get(v___x_493_, 7);
v_nextExprIdx_502_ = lean_ctor_get(v___x_493_, 8);
v_exprMVarArgs_503_ = lean_ctor_get(v___x_493_, 9);
v_exprFVarArgs_504_ = lean_ctor_get(v___x_493_, 10);
v_toProcess_505_ = lean_ctor_get(v___x_493_, 11);
v_isSharedCheck_514_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_514_ == 0)
{
v___x_507_ = v___x_493_;
v_isShared_508_ = v_isSharedCheck_514_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_toProcess_505_);
lean_inc(v_exprFVarArgs_504_);
lean_inc(v_exprMVarArgs_503_);
lean_inc(v_nextExprIdx_502_);
lean_inc(v_newLetDecls_501_);
lean_inc(v_newLocalDeclsForMVars_500_);
lean_inc(v_newLocalDecls_499_);
lean_inc(v_levelArgs_498_);
lean_inc(v_nextLevelIdx_497_);
lean_inc(v_levelParams_496_);
lean_inc(v_visitedExpr_495_);
lean_inc(v_visitedLevel_494_);
lean_dec(v___x_493_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_514_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_509_; lean_object* v___x_511_; 
lean_inc(v___y_491_);
lean_inc(v_a_470_);
v___x_509_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_494_, v_a_470_, v___y_491_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 0, v___x_509_);
v___x_511_ = v___x_507_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_visitedExpr_495_);
lean_ctor_set(v_reuseFailAlloc_513_, 2, v_levelParams_496_);
lean_ctor_set(v_reuseFailAlloc_513_, 3, v_nextLevelIdx_497_);
lean_ctor_set(v_reuseFailAlloc_513_, 4, v_levelArgs_498_);
lean_ctor_set(v_reuseFailAlloc_513_, 5, v_newLocalDecls_499_);
lean_ctor_set(v_reuseFailAlloc_513_, 6, v_newLocalDeclsForMVars_500_);
lean_ctor_set(v_reuseFailAlloc_513_, 7, v_newLetDecls_501_);
lean_ctor_set(v_reuseFailAlloc_513_, 8, v_nextExprIdx_502_);
lean_ctor_set(v_reuseFailAlloc_513_, 9, v_exprMVarArgs_503_);
lean_ctor_set(v_reuseFailAlloc_513_, 10, v_exprFVarArgs_504_);
lean_ctor_set(v_reuseFailAlloc_513_, 11, v_toProcess_505_);
v___x_511_ = v_reuseFailAlloc_513_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
lean_object* v___x_512_; 
v___x_512_ = lean_st_ref_put(v_a_344_, v___x_511_);
v___y_472_ = v___y_487_;
v_a_473_ = v___y_491_;
goto v___jp_471_;
}
}
}
else
{
lean_dec(v___y_487_);
lean_dec_ref_known(v_x_343_, 2);
struct lean_results_1 _res = {v___y_491_, v___y_492_};
return _res;
}
}
}
v___jp_516_:
{
uint8_t v___x_518_; 
v___x_518_ = l_Lean_Level_hasMVar(v_a_470_);
if (v___x_518_ == 0)
{
uint8_t v___x_519_; 
v___x_519_ = l_Lean_Level_hasParam(v_a_470_);
if (v___x_519_ == 0)
{
lean_inc(v_a_470_);
v___y_472_ = v_a_517_;
v_a_473_ = v_a_470_;
goto v___jp_471_;
}
else
{
v___y_487_ = v_a_517_;
goto v___jp_486_;
}
}
else
{
v___y_487_ = v_a_517_;
goto v___jp_486_;
}
}
v___jp_520_:
{
lean_object* v___x_521_; lean_object* v_visitedLevel_522_; lean_object* v___x_523_; 
v___x_521_ = lean_st_ref_get(v_a_344_);
v_visitedLevel_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc_ref(v_visitedLevel_522_);
lean_dec(v___x_521_);
v___x_523_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_522_, v_a_469_);
lean_dec_ref(v_visitedLevel_522_);
if (!lean_is_scalar(v___x_523_))
{
lean_object* v_val_548_; 
v_val_548_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_val_548_);
lean_dec_ref_known(v___x_523_, 1);
v_a_517_ = v_val_548_;
goto v___jp_516_;
}
else
{
lean_object* v___y_524_; uint8_t v___y_525_; 
lean_inc(v_a_469_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_469_, v_a_344_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
if (v___y_525_ == 0)
{
lean_object* v___x_526_; lean_object* v_visitedLevel_527_; lean_object* v_visitedExpr_528_; lean_object* v_levelParams_529_; lean_object* v_nextLevelIdx_530_; lean_object* v_levelArgs_531_; lean_object* v_newLocalDecls_532_; lean_object* v_newLocalDeclsForMVars_533_; lean_object* v_newLetDecls_534_; lean_object* v_nextExprIdx_535_; lean_object* v_exprMVarArgs_536_; lean_object* v_exprFVarArgs_537_; lean_object* v_toProcess_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_547_; 
v___x_526_ = lean_st_ref_take(v_a_344_);
v_visitedLevel_527_ = lean_ctor_get(v___x_526_, 0);
v_visitedExpr_528_ = lean_ctor_get(v___x_526_, 1);
v_levelParams_529_ = lean_ctor_get(v___x_526_, 2);
v_nextLevelIdx_530_ = lean_ctor_get(v___x_526_, 3);
v_levelArgs_531_ = lean_ctor_get(v___x_526_, 4);
v_newLocalDecls_532_ = lean_ctor_get(v___x_526_, 5);
v_newLocalDeclsForMVars_533_ = lean_ctor_get(v___x_526_, 6);
v_newLetDecls_534_ = lean_ctor_get(v___x_526_, 7);
v_nextExprIdx_535_ = lean_ctor_get(v___x_526_, 8);
v_exprMVarArgs_536_ = lean_ctor_get(v___x_526_, 9);
v_exprFVarArgs_537_ = lean_ctor_get(v___x_526_, 10);
v_toProcess_538_ = lean_ctor_get(v___x_526_, 11);
v_isSharedCheck_547_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_547_ == 0)
{
v___x_540_ = v___x_526_;
v_isShared_541_ = v_isSharedCheck_547_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_toProcess_538_);
lean_inc(v_exprFVarArgs_537_);
lean_inc(v_exprMVarArgs_536_);
lean_inc(v_nextExprIdx_535_);
lean_inc(v_newLetDecls_534_);
lean_inc(v_newLocalDeclsForMVars_533_);
lean_inc(v_newLocalDecls_532_);
lean_inc(v_levelArgs_531_);
lean_inc(v_nextLevelIdx_530_);
lean_inc(v_levelParams_529_);
lean_inc(v_visitedExpr_528_);
lean_inc(v_visitedLevel_527_);
lean_dec(v___x_526_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_547_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_542_; lean_object* v___x_544_; 
lean_inc(v___y_524_);
lean_inc(v_a_469_);
v___x_542_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_527_, v_a_469_, v___y_524_);
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 0, v___x_542_);
v___x_544_ = v___x_540_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_542_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_visitedExpr_528_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v_levelParams_529_);
lean_ctor_set(v_reuseFailAlloc_546_, 3, v_nextLevelIdx_530_);
lean_ctor_set(v_reuseFailAlloc_546_, 4, v_levelArgs_531_);
lean_ctor_set(v_reuseFailAlloc_546_, 5, v_newLocalDecls_532_);
lean_ctor_set(v_reuseFailAlloc_546_, 6, v_newLocalDeclsForMVars_533_);
lean_ctor_set(v_reuseFailAlloc_546_, 7, v_newLetDecls_534_);
lean_ctor_set(v_reuseFailAlloc_546_, 8, v_nextExprIdx_535_);
lean_ctor_set(v_reuseFailAlloc_546_, 9, v_exprMVarArgs_536_);
lean_ctor_set(v_reuseFailAlloc_546_, 10, v_exprFVarArgs_537_);
lean_ctor_set(v_reuseFailAlloc_546_, 11, v_toProcess_538_);
v___x_544_ = v_reuseFailAlloc_546_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
lean_object* v___x_545_; 
v___x_545_ = lean_st_ref_put(v_a_344_, v___x_544_);
v_a_517_ = v___y_524_;
goto v___jp_516_;
}
}
}
else
{
lean_dec_ref_known(v_x_343_, 2);
struct lean_results_1 _res = {v___y_524_, v___y_525_};
return _res;
}
}
}
}
default: 
{
return l_Lean_Meta_Closure_mkNewLevelParam___redArg(v_x_343_, v_a_344_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___redArg___boxed(lean_object* v_x_553_, lean_object* v_a_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_res_556_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_x_553_, v_a_554_);
v_res_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_556_, 0, _res.v0);
}
lean_dec(v_a_554_);
return v_res_556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevelAux(lean_object* v_x_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
return l_Lean_Meta_Closure_collectLevelAux___redArg(v_x_557_, v_a_559_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___boxed(lean_object* v_x_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_){
_start:
{
lean_object* v_res_575_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux(v_x_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v_res_575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_575_, 0, _res.v0);
}
lean_dec(v_a_573_);
lean_dec_ref(v_a_572_);
lean_dec(v_a_571_);
lean_dec_ref(v_a_570_);
lean_dec(v_a_569_);
lean_dec_ref(v_a_568_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1(lean_object* v_00_u03b2_576_, lean_object* v_m_577_, lean_object* v_a_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_m_577_, v_a_578_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___boxed(lean_object* v_00_u03b2_580_, lean_object* v_m_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1(v_00_u03b2_580_, v_m_581_, v_a_582_);
lean_dec(v_a_582_);
lean_dec_ref(v_m_581_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2(lean_object* v_00_u03b2_584_, lean_object* v_m_585_, lean_object* v_a_586_, lean_object* v_b_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_m_585_, v_a_586_, v_b_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1(lean_object* v_00_u03b2_589_, lean_object* v_a_590_, lean_object* v_x_591_){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(v_a_590_, v_x_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___boxed(lean_object* v_00_u03b2_593_, lean_object* v_a_594_, lean_object* v_x_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1(v_00_u03b2_593_, v_a_594_, v_x_595_);
lean_dec(v_x_595_);
lean_dec(v_a_594_);
return v_res_596_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3(lean_object* v_00_u03b2_597_, lean_object* v_a_598_, lean_object* v_x_599_){
_start:
{
uint8_t v___x_600_; 
v___x_600_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(v_a_598_, v_x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___boxed(lean_object* v_00_u03b2_601_, lean_object* v_a_602_, lean_object* v_x_603_){
_start:
{
uint8_t v_res_604_; lean_object* v_r_605_; 
v_res_604_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3(v_00_u03b2_601_, v_a_602_, v_x_603_);
lean_dec(v_x_603_);
lean_dec(v_a_602_);
v_r_605_ = lean_box(v_res_604_);
return v_r_605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4(lean_object* v_00_u03b2_606_, lean_object* v_data_607_){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(v_data_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5(lean_object* v_00_u03b2_609_, lean_object* v_a_610_, lean_object* v_b_611_, lean_object* v_x_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(v_a_610_, v_b_611_, v_x_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_614_, lean_object* v_i_615_, lean_object* v_source_616_, lean_object* v_target_617_){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(v_i_615_, v_source_616_, v_target_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_619_, lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(v_x_620_, v_x_621_);
return v___x_622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevel___redArg(lean_object* v_u_623_, lean_object* v_a_624_){
_start:
{
uint8_t v___x_657_; 
v___x_657_ = l_Lean_Level_hasMVar(v_u_623_);
if (v___x_657_ == 0)
{
uint8_t v___x_658_; 
v___x_658_ = l_Lean_Level_hasParam(v_u_623_);
if (v___x_658_ == 0)
{
uint8_t v_tag_659_; 
v_tag_659_ = 0;
struct lean_results_1 _res = {v_u_623_, v_tag_659_};
return _res;
}
else
{
goto v___jp_626_;
}
}
else
{
goto v___jp_626_;
}
v___jp_626_:
{
lean_object* v___x_627_; lean_object* v_visitedLevel_628_; lean_object* v___x_629_; 
v___x_627_ = lean_st_ref_get(v_a_624_);
v_visitedLevel_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc_ref(v_visitedLevel_628_);
lean_dec(v___x_627_);
v___x_629_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_628_, v_u_623_);
lean_dec_ref(v_visitedLevel_628_);
if (!lean_is_scalar(v___x_629_))
{
lean_object* v_val_655_; uint8_t v_tag_656_; 
lean_dec(v_u_623_);
v_val_655_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_val_655_);
lean_dec_ref_known(v___x_629_, 1);
v_tag_656_ = 0;
struct lean_results_1 _res = {v_val_655_, v_tag_656_};
return _res;
}
else
{
lean_object* v___y_630_; uint8_t v___y_631_; 
lean_inc(v_u_623_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevelAux___redArg(v_u_623_, v_a_624_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
lean_object* v___x_632_; lean_object* v_visitedLevel_633_; lean_object* v_visitedExpr_634_; lean_object* v_levelParams_635_; lean_object* v_nextLevelIdx_636_; lean_object* v_levelArgs_637_; lean_object* v_newLocalDecls_638_; lean_object* v_newLocalDeclsForMVars_639_; lean_object* v_newLetDecls_640_; lean_object* v_nextExprIdx_641_; lean_object* v_exprMVarArgs_642_; lean_object* v_exprFVarArgs_643_; lean_object* v_toProcess_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_654_; 
v___x_632_ = lean_st_ref_take(v_a_624_);
v_visitedLevel_633_ = lean_ctor_get(v___x_632_, 0);
v_visitedExpr_634_ = lean_ctor_get(v___x_632_, 1);
v_levelParams_635_ = lean_ctor_get(v___x_632_, 2);
v_nextLevelIdx_636_ = lean_ctor_get(v___x_632_, 3);
v_levelArgs_637_ = lean_ctor_get(v___x_632_, 4);
v_newLocalDecls_638_ = lean_ctor_get(v___x_632_, 5);
v_newLocalDeclsForMVars_639_ = lean_ctor_get(v___x_632_, 6);
v_newLetDecls_640_ = lean_ctor_get(v___x_632_, 7);
v_nextExprIdx_641_ = lean_ctor_get(v___x_632_, 8);
v_exprMVarArgs_642_ = lean_ctor_get(v___x_632_, 9);
v_exprFVarArgs_643_ = lean_ctor_get(v___x_632_, 10);
v_toProcess_644_ = lean_ctor_get(v___x_632_, 11);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_654_ == 0)
{
v___x_646_ = v___x_632_;
v_isShared_647_ = v_isSharedCheck_654_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_toProcess_644_);
lean_inc(v_exprFVarArgs_643_);
lean_inc(v_exprMVarArgs_642_);
lean_inc(v_nextExprIdx_641_);
lean_inc(v_newLetDecls_640_);
lean_inc(v_newLocalDeclsForMVars_639_);
lean_inc(v_newLocalDecls_638_);
lean_inc(v_levelArgs_637_);
lean_inc(v_nextLevelIdx_636_);
lean_inc(v_levelParams_635_);
lean_inc(v_visitedExpr_634_);
lean_inc(v_visitedLevel_633_);
lean_dec(v___x_632_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_654_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_648_; lean_object* v___x_650_; 
lean_inc(v___y_630_);
v___x_648_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_633_, v_u_623_, v___y_630_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 0, v___x_648_);
v___x_650_ = v___x_646_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_648_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_visitedExpr_634_);
lean_ctor_set(v_reuseFailAlloc_653_, 2, v_levelParams_635_);
lean_ctor_set(v_reuseFailAlloc_653_, 3, v_nextLevelIdx_636_);
lean_ctor_set(v_reuseFailAlloc_653_, 4, v_levelArgs_637_);
lean_ctor_set(v_reuseFailAlloc_653_, 5, v_newLocalDecls_638_);
lean_ctor_set(v_reuseFailAlloc_653_, 6, v_newLocalDeclsForMVars_639_);
lean_ctor_set(v_reuseFailAlloc_653_, 7, v_newLetDecls_640_);
lean_ctor_set(v_reuseFailAlloc_653_, 8, v_nextExprIdx_641_);
lean_ctor_set(v_reuseFailAlloc_653_, 9, v_exprMVarArgs_642_);
lean_ctor_set(v_reuseFailAlloc_653_, 10, v_exprFVarArgs_643_);
lean_ctor_set(v_reuseFailAlloc_653_, 11, v_toProcess_644_);
v___x_650_ = v_reuseFailAlloc_653_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
lean_object* v___x_651_; uint8_t v_tag_652_; 
v___x_651_ = lean_st_ref_put(v_a_624_, v___x_650_);
v_tag_652_ = 0;
struct lean_results_1 _res = {v___y_630_, v_tag_652_};
return _res;
}
}
}
else
{
lean_dec(v_u_623_);
struct lean_results_1 _res = {v___y_630_, v___y_631_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___redArg___boxed(lean_object* v_u_660_, lean_object* v_a_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevel___redArg(v_u_660_, v_a_661_);
v_res_663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_663_, 0, _res.v0);
}
lean_dec(v_a_661_);
return v_res_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectLevel(lean_object* v_u_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
return l_Lean_Meta_Closure_collectLevel___redArg(v_u_664_, v_a_666_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___boxed(lean_object* v_u_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_){
_start:
{
lean_object* v_res_682_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevel(v_u_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_);
v_res_682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_682_, 0, _res.v0);
}
lean_dec(v_a_680_);
lean_dec_ref(v_a_679_);
lean_dec(v_a_678_);
lean_dec_ref(v_a_677_);
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
return v_res_682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(lean_object* v_e_683_, lean_object* v___y_684_){
_start:
{
uint8_t v___x_686_; 
v___x_686_ = l_Lean_Expr_hasMVar(v_e_683_);
if (v___x_686_ == 0)
{
uint8_t v_tag_687_; 
v_tag_687_ = 0;
struct lean_results_1 _res = {v_e_683_, v_tag_687_};
return _res;
}
else
{
lean_object* v___x_688_; lean_object* v_mctx_689_; lean_object* v___x_690_; lean_object* v_fst_691_; lean_object* v_snd_692_; lean_object* v___x_693_; lean_object* v_cache_694_; lean_object* v_zetaDeltaFVarIds_695_; lean_object* v_postponed_696_; lean_object* v_diag_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_706_; 
v___x_688_ = lean_st_ref_get(v___y_684_);
v_mctx_689_ = lean_ctor_get(v___x_688_, 0);
lean_inc_ref(v_mctx_689_);
lean_dec(v___x_688_);
v___x_690_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_683_, v_mctx_689_);
v_fst_691_ = lean_ctor_get(v___x_690_, 0);
lean_inc(v_fst_691_);
v_snd_692_ = lean_ctor_get(v___x_690_, 1);
lean_inc(v_snd_692_);
lean_dec_ref(v___x_690_);
v___x_693_ = lean_st_ref_take(v___y_684_);
v_cache_694_ = lean_ctor_get(v___x_693_, 1);
v_zetaDeltaFVarIds_695_ = lean_ctor_get(v___x_693_, 2);
v_postponed_696_ = lean_ctor_get(v___x_693_, 3);
v_diag_697_ = lean_ctor_get(v___x_693_, 4);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_706_ == 0)
{
lean_object* v_unused_707_; 
v_unused_707_ = lean_ctor_get(v___x_693_, 0);
lean_dec(v_unused_707_);
v___x_699_ = v___x_693_;
v_isShared_700_ = v_isSharedCheck_706_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_diag_697_);
lean_inc(v_postponed_696_);
lean_inc(v_zetaDeltaFVarIds_695_);
lean_inc(v_cache_694_);
lean_dec(v___x_693_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_706_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_702_; 
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 0, v_snd_692_);
v___x_702_ = v___x_699_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_snd_692_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_cache_694_);
lean_ctor_set(v_reuseFailAlloc_705_, 2, v_zetaDeltaFVarIds_695_);
lean_ctor_set(v_reuseFailAlloc_705_, 3, v_postponed_696_);
lean_ctor_set(v_reuseFailAlloc_705_, 4, v_diag_697_);
v___x_702_ = v_reuseFailAlloc_705_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___x_703_; uint8_t v_tag_704_; 
v___x_703_ = lean_st_ref_put(v___y_684_, v___x_702_);
v_tag_704_ = 0;
struct lean_results_1 _res = {v_fst_691_, v_tag_704_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg___boxed(lean_object* v_e_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
lean_object* v_res_711_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(v_e_708_, v___y_709_);
v_res_711_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_711_, 0, _res.v0);
}
lean_dec(v___y_709_);
return v_res_711_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0(lean_object* v_e_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(v_e_712_, v___y_716_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___boxed(lean_object* v_e_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0(v_e_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_preprocess(lean_object* v_e_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
lean_object* v___y_739_; uint8_t v___y_740_; uint8_t v_zetaDelta_741_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(v_e_731_, v_a_735_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
v_zetaDelta_741_ = lean_ctor_get_uint8(v_a_732_, 0);
if (v_zetaDelta_741_ == 0)
{
uint8_t v_hasLetDecls_742_; 
v_hasLetDecls_742_ = lean_ctor_get_uint8(v_a_732_, 1);
if (v_hasLetDecls_742_ == 0)
{
struct lean_results_1 _res = {v___y_739_, v___y_740_};
return _res;
}
else
{
uint8_t v___x_743_; lean_object* v___y_744_; uint8_t v___y_745_; 
v___x_743_ = 0;
lean_inc(v___y_739_);
{
struct lean_results_1 _res = l_Lean_Meta_check(v___y_739_, v___x_743_, v_a_734_, v_a_735_, v_a_736_, v_a_737_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
uint8_t v_tag_746_; 
lean_dec(v___y_744_);
v_tag_746_ = 0;
struct lean_results_1 _res = {v___y_739_, v_tag_746_};
return _res;
}
else
{
uint8_t v_tag_747_; 
lean_dec(v___y_739_);
v_tag_747_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_747_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_739_, v___y_740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_preprocess___boxed(lean_object* v_e_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
lean_object* v_res_756_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_preprocess(v_e_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
return v_res_756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNextUserName___redArg(lean_object* v_a_760_){
_start:
{
lean_object* v___x_762_; lean_object* v_nextExprIdx_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v_visitedLevel_767_; lean_object* v_visitedExpr_768_; lean_object* v_levelParams_769_; lean_object* v_nextLevelIdx_770_; lean_object* v_levelArgs_771_; lean_object* v_newLocalDecls_772_; lean_object* v_newLocalDeclsForMVars_773_; lean_object* v_newLetDecls_774_; lean_object* v_nextExprIdx_775_; lean_object* v_exprMVarArgs_776_; lean_object* v_exprFVarArgs_777_; lean_object* v_toProcess_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_789_; 
v___x_762_ = lean_st_ref_get(v_a_760_);
v_nextExprIdx_763_ = lean_ctor_get(v___x_762_, 8);
lean_inc(v_nextExprIdx_763_);
lean_dec(v___x_762_);
v___x_764_ = ((lean_object*)(l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1));
v___x_765_ = lean_name_append_index_after(v___x_764_, v_nextExprIdx_763_);
v___x_766_ = lean_st_ref_take(v_a_760_);
v_visitedLevel_767_ = lean_ctor_get(v___x_766_, 0);
v_visitedExpr_768_ = lean_ctor_get(v___x_766_, 1);
v_levelParams_769_ = lean_ctor_get(v___x_766_, 2);
v_nextLevelIdx_770_ = lean_ctor_get(v___x_766_, 3);
v_levelArgs_771_ = lean_ctor_get(v___x_766_, 4);
v_newLocalDecls_772_ = lean_ctor_get(v___x_766_, 5);
v_newLocalDeclsForMVars_773_ = lean_ctor_get(v___x_766_, 6);
v_newLetDecls_774_ = lean_ctor_get(v___x_766_, 7);
v_nextExprIdx_775_ = lean_ctor_get(v___x_766_, 8);
v_exprMVarArgs_776_ = lean_ctor_get(v___x_766_, 9);
v_exprFVarArgs_777_ = lean_ctor_get(v___x_766_, 10);
v_toProcess_778_ = lean_ctor_get(v___x_766_, 11);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_789_ == 0)
{
v___x_780_ = v___x_766_;
v_isShared_781_ = v_isSharedCheck_789_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_toProcess_778_);
lean_inc(v_exprFVarArgs_777_);
lean_inc(v_exprMVarArgs_776_);
lean_inc(v_nextExprIdx_775_);
lean_inc(v_newLetDecls_774_);
lean_inc(v_newLocalDeclsForMVars_773_);
lean_inc(v_newLocalDecls_772_);
lean_inc(v_levelArgs_771_);
lean_inc(v_nextLevelIdx_770_);
lean_inc(v_levelParams_769_);
lean_inc(v_visitedExpr_768_);
lean_inc(v_visitedLevel_767_);
lean_dec(v___x_766_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_789_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_785_; 
v___x_782_ = lean_unsigned_to_nat(1u);
v___x_783_ = lean_nat_add(v_nextExprIdx_775_, v___x_782_);
lean_dec(v_nextExprIdx_775_);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 8, v___x_783_);
v___x_785_ = v___x_780_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_visitedLevel_767_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_visitedExpr_768_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v_levelParams_769_);
lean_ctor_set(v_reuseFailAlloc_788_, 3, v_nextLevelIdx_770_);
lean_ctor_set(v_reuseFailAlloc_788_, 4, v_levelArgs_771_);
lean_ctor_set(v_reuseFailAlloc_788_, 5, v_newLocalDecls_772_);
lean_ctor_set(v_reuseFailAlloc_788_, 6, v_newLocalDeclsForMVars_773_);
lean_ctor_set(v_reuseFailAlloc_788_, 7, v_newLetDecls_774_);
lean_ctor_set(v_reuseFailAlloc_788_, 8, v___x_783_);
lean_ctor_set(v_reuseFailAlloc_788_, 9, v_exprMVarArgs_776_);
lean_ctor_set(v_reuseFailAlloc_788_, 10, v_exprFVarArgs_777_);
lean_ctor_set(v_reuseFailAlloc_788_, 11, v_toProcess_778_);
v___x_785_ = v_reuseFailAlloc_788_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_786_; uint8_t v_tag_787_; 
v___x_786_ = lean_st_ref_put(v_a_760_, v___x_785_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_765_, v_tag_787_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___boxed(lean_object* v_a_790_, lean_object* v_a_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkNextUserName___redArg(v_a_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v_a_790_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkNextUserName(lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
return l_Lean_Meta_Closure_mkNextUserName___redArg(v_a_794_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___boxed(lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkNextUserName(v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
return v_res_809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushToProcess___redArg(lean_object* v_elem_810_, lean_object* v_a_811_){
_start:
{
lean_object* v___x_813_; lean_object* v_visitedLevel_814_; lean_object* v_visitedExpr_815_; lean_object* v_levelParams_816_; lean_object* v_nextLevelIdx_817_; lean_object* v_levelArgs_818_; lean_object* v_newLocalDecls_819_; lean_object* v_newLocalDeclsForMVars_820_; lean_object* v_newLetDecls_821_; lean_object* v_nextExprIdx_822_; lean_object* v_exprMVarArgs_823_; lean_object* v_exprFVarArgs_824_; lean_object* v_toProcess_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_836_; 
v___x_813_ = lean_st_ref_take(v_a_811_);
v_visitedLevel_814_ = lean_ctor_get(v___x_813_, 0);
v_visitedExpr_815_ = lean_ctor_get(v___x_813_, 1);
v_levelParams_816_ = lean_ctor_get(v___x_813_, 2);
v_nextLevelIdx_817_ = lean_ctor_get(v___x_813_, 3);
v_levelArgs_818_ = lean_ctor_get(v___x_813_, 4);
v_newLocalDecls_819_ = lean_ctor_get(v___x_813_, 5);
v_newLocalDeclsForMVars_820_ = lean_ctor_get(v___x_813_, 6);
v_newLetDecls_821_ = lean_ctor_get(v___x_813_, 7);
v_nextExprIdx_822_ = lean_ctor_get(v___x_813_, 8);
v_exprMVarArgs_823_ = lean_ctor_get(v___x_813_, 9);
v_exprFVarArgs_824_ = lean_ctor_get(v___x_813_, 10);
v_toProcess_825_ = lean_ctor_get(v___x_813_, 11);
v_isSharedCheck_836_ = !lean_is_exclusive(v___x_813_);
if (v_isSharedCheck_836_ == 0)
{
v___x_827_ = v___x_813_;
v_isShared_828_ = v_isSharedCheck_836_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_toProcess_825_);
lean_inc(v_exprFVarArgs_824_);
lean_inc(v_exprMVarArgs_823_);
lean_inc(v_nextExprIdx_822_);
lean_inc(v_newLetDecls_821_);
lean_inc(v_newLocalDeclsForMVars_820_);
lean_inc(v_newLocalDecls_819_);
lean_inc(v_levelArgs_818_);
lean_inc(v_nextLevelIdx_817_);
lean_inc(v_levelParams_816_);
lean_inc(v_visitedExpr_815_);
lean_inc(v_visitedLevel_814_);
lean_dec(v___x_813_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_836_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_832_; 
v___x_829_ = lean_box(0);
v___x_830_ = lean_array_push(v_toProcess_825_, v_elem_810_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 11, v___x_830_);
v___x_832_ = v___x_827_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_visitedLevel_814_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_visitedExpr_815_);
lean_ctor_set(v_reuseFailAlloc_835_, 2, v_levelParams_816_);
lean_ctor_set(v_reuseFailAlloc_835_, 3, v_nextLevelIdx_817_);
lean_ctor_set(v_reuseFailAlloc_835_, 4, v_levelArgs_818_);
lean_ctor_set(v_reuseFailAlloc_835_, 5, v_newLocalDecls_819_);
lean_ctor_set(v_reuseFailAlloc_835_, 6, v_newLocalDeclsForMVars_820_);
lean_ctor_set(v_reuseFailAlloc_835_, 7, v_newLetDecls_821_);
lean_ctor_set(v_reuseFailAlloc_835_, 8, v_nextExprIdx_822_);
lean_ctor_set(v_reuseFailAlloc_835_, 9, v_exprMVarArgs_823_);
lean_ctor_set(v_reuseFailAlloc_835_, 10, v_exprFVarArgs_824_);
lean_ctor_set(v_reuseFailAlloc_835_, 11, v___x_830_);
v___x_832_ = v_reuseFailAlloc_835_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
lean_object* v___x_833_; uint8_t v_tag_834_; 
v___x_833_ = lean_st_ref_put(v_a_811_, v___x_832_);
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_829_, v_tag_834_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___redArg___boxed(lean_object* v_elem_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v_res_840_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushToProcess___redArg(v_elem_837_, v_a_838_);
v_res_840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_840_, 0, _res.v0);
}
lean_dec(v_a_838_);
return v_res_840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushToProcess(lean_object* v_elem_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_){
_start:
{
return l_Lean_Meta_Closure_pushToProcess___redArg(v_elem_841_, v_a_843_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___boxed(lean_object* v_elem_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushToProcess(v_elem_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec(v_a_853_);
lean_dec_ref(v_a_852_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(lean_object* v_mvarId_860_, lean_object* v___y_861_){
_start:
{
lean_object* v___x_863_; lean_object* v_mctx_864_; lean_object* v___x_865_; uint8_t v_tag_866_; 
v___x_863_ = lean_st_ref_get(v___y_861_);
v_mctx_864_ = lean_ctor_get(v___x_863_, 0);
lean_inc_ref(v_mctx_864_);
lean_dec(v___x_863_);
v___x_865_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_864_, v_mvarId_860_);
lean_dec_ref(v_mctx_864_);
v_tag_866_ = 0;
struct lean_results_1 _res = {v___x_865_, v_tag_866_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg___boxed(lean_object* v_mvarId_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(v_mvarId_867_, v___y_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec(v_mvarId_867_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4(lean_object* v_mvarId_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(v_mvarId_871_, v___y_875_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___boxed(lean_object* v_mvarId_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v_res_889_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4(v_mvarId_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
v_res_889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_889_, 0, _res.v0);
}
lean_dec(v___y_887_);
lean_dec_ref(v___y_886_);
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
lean_dec(v_mvarId_881_);
return v_res_889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0(lean_object* v_k_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v_b_893_, lean_object* v_c_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
lean_object* v___x_900_; 
lean_inc(v___y_898_);
lean_inc_ref(v___y_897_);
lean_inc(v___y_896_);
lean_inc_ref(v___y_895_);
lean_inc(v___y_892_);
lean_inc_ref(v___y_891_);
v___x_900_ = lean_apply_9(v_k_890_, v_b_893_, v_c_894_, v___y_891_, v___y_892_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_900_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_900_);
lean_dec_ref(v___x_900_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0___boxed(lean_object* v_k_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v_b_904_, lean_object* v_c_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
lean_object* v_res_911_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0(v_k_901_, v___y_902_, v___y_903_, v_b_904_, v_c_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
v_res_911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_911_, 0, _res.v0);
}
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
return v_res_911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(lean_object* v_type_912_, lean_object* v_maxFVars_x3f_913_, lean_object* v_k_914_, uint8_t v_cleanupAnnotations_915_, uint8_t v_whnfType_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_){
_start:
{
lean_object* v___f_924_; lean_object* v___y_925_; uint8_t v___y_926_; 
lean_inc(v___y_918_);
lean_inc_ref(v___y_917_);
v___f_924_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_924_, 0, v_k_914_);
lean_closure_set(v___f_924_, 1, v___y_917_);
lean_closure_set(v___f_924_, 2, v___y_918_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_912_, v_maxFVars_x3f_913_, v___f_924_, v_cleanupAnnotations_915_, v_whnfType_916_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
struct lean_results_1 _res = {v___y_925_, v___y_926_};
return _res;
}
else
{
uint8_t v_tag_927_; 
v_tag_927_ = 1;
struct lean_results_1 _res = {v___y_925_, v_tag_927_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___boxed(lean_object* v_type_928_, lean_object* v_maxFVars_x3f_929_, lean_object* v_k_930_, lean_object* v_cleanupAnnotations_931_, lean_object* v_whnfType_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_940_; uint8_t v_whnfType_boxed_941_; lean_object* v_res_942_; 
v_cleanupAnnotations_boxed_940_ = lean_unbox(v_cleanupAnnotations_931_);
v_whnfType_boxed_941_ = lean_unbox(v_whnfType_932_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(v_type_928_, v_maxFVars_x3f_929_, v_k_930_, v_cleanupAnnotations_boxed_940_, v_whnfType_boxed_941_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
return v_res_942_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5(lean_object* v_00_u03b1_943_, lean_object* v_type_944_, lean_object* v_maxFVars_x3f_945_, lean_object* v_k_946_, uint8_t v_cleanupAnnotations_947_, uint8_t v_whnfType_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(v_type_944_, v_maxFVars_x3f_945_, v_k_946_, v_cleanupAnnotations_947_, v_whnfType_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___boxed(lean_object* v_00_u03b1_958_, lean_object* v_type_959_, lean_object* v_maxFVars_x3f_960_, lean_object* v_k_961_, lean_object* v_cleanupAnnotations_962_, lean_object* v_whnfType_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_971_; uint8_t v_whnfType_boxed_972_; lean_object* v_res_973_; 
v_cleanupAnnotations_boxed_971_ = lean_unbox(v_cleanupAnnotations_962_);
v_whnfType_boxed_972_ = lean_unbox(v_whnfType_963_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5(v_00_u03b1_958_, v_type_959_, v_maxFVars_x3f_960_, v_k_961_, v_cleanupAnnotations_boxed_971_, v_whnfType_boxed_972_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_);
v_res_973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_973_, 0, _res.v0);
}
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(lean_object* v_a_974_, lean_object* v_x_975_){
_start:
{
if (!lean_is_scalar(v_x_975_))
{
lean_object* v_key_977_; lean_object* v_value_978_; lean_object* v_tail_979_; uint8_t v___x_980_; 
v_key_977_ = lean_ctor_get(v_x_975_, 0);
v_value_978_ = lean_ctor_get(v_x_975_, 1);
v_tail_979_ = lean_ctor_get(v_x_975_, 2);
v___x_980_ = l_Lean_ExprStructEq_beq(v_key_977_, v_a_974_);
if (v___x_980_ == 0)
{
v_x_975_ = v_tail_979_;
goto _start;
}
else
{
lean_object* v___x_982_; 
lean_inc(v_value_978_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v_value_978_);
return v___x_982_;
}
}
else
{
lean_object* v___x_976_; 
v___x_976_ = lean_box(0);
return v___x_976_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg___boxed(lean_object* v_a_983_, lean_object* v_x_984_){
_start:
{
lean_object* v_res_985_; 
v_res_985_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(v_a_983_, v_x_984_);
lean_dec(v_x_984_);
lean_dec_ref(v_a_983_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(lean_object* v_m_986_, lean_object* v_a_987_){
_start:
{
lean_object* v_buckets_988_; lean_object* v___x_989_; uint64_t v___x_990_; uint64_t v___x_991_; uint64_t v___x_992_; uint64_t v_fold_993_; uint64_t v___x_994_; uint64_t v___x_995_; uint64_t v___x_996_; size_t v___x_997_; size_t v___x_998_; size_t v___x_999_; size_t v___x_1000_; size_t v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v_buckets_988_ = lean_ctor_get(v_m_986_, 1);
v___x_989_ = lean_array_get_size(v_buckets_988_);
v___x_990_ = l_Lean_ExprStructEq_hash(v_a_987_);
v___x_991_ = 32ULL;
v___x_992_ = lean_uint64_shift_right(v___x_990_, v___x_991_);
v_fold_993_ = lean_uint64_xor(v___x_990_, v___x_992_);
v___x_994_ = 16ULL;
v___x_995_ = lean_uint64_shift_right(v_fold_993_, v___x_994_);
v___x_996_ = lean_uint64_xor(v_fold_993_, v___x_995_);
v___x_997_ = lean_uint64_to_usize(v___x_996_);
v___x_998_ = lean_usize_of_nat(v___x_989_);
v___x_999_ = ((size_t)1ULL);
v___x_1000_ = lean_usize_sub(v___x_998_, v___x_999_);
v___x_1001_ = lean_usize_land(v___x_997_, v___x_1000_);
v___x_1002_ = lean_array_uget_borrowed(v_buckets_988_, v___x_1001_);
v___x_1003_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(v_a_987_, v___x_1002_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg___boxed(lean_object* v_m_1004_, lean_object* v_a_1005_){
_start:
{
lean_object* v_res_1006_; 
v_res_1006_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_m_1004_, v_a_1005_);
lean_dec_ref(v_a_1005_);
lean_dec_ref(v_m_1004_);
return v_res_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(lean_object* v_x_1007_, lean_object* v_x_1008_, lean_object* v___y_1009_){
_start:
{
if (!lean_is_scalar(v_x_1007_))
{
lean_object* v_head_1013_; lean_object* v_tail_1014_; lean_object* v___x_1016_; uint8_t v_isShared_1017_; uint8_t v_isSharedCheck_1026_; 
v_head_1013_ = lean_ctor_get(v_x_1007_, 0);
v_tail_1014_ = lean_ctor_get(v_x_1007_, 1);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_x_1007_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1016_ = v_x_1007_;
v_isShared_1017_ = v_isSharedCheck_1026_;
goto v_resetjp_1015_;
}
else
{
lean_inc(v_tail_1014_);
lean_inc(v_head_1013_);
lean_dec(v_x_1007_);
v___x_1016_ = lean_box(0);
v_isShared_1017_ = v_isSharedCheck_1026_;
goto v_resetjp_1015_;
}
v_resetjp_1015_:
{
lean_object* v___y_1018_; uint8_t v___y_1019_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevel___redArg(v_head_1013_, v___y_1009_);
v___y_1018_ = _res.v0;
v___y_1019_ = _res.v1;
}
if (v___y_1019_ == 0)
{
lean_object* v___x_1021_; 
if (v_isShared_1017_ == 0)
{
lean_ctor_set(v___x_1016_, 1, v_x_1008_);
lean_ctor_set(v___x_1016_, 0, v___y_1018_);
v___x_1021_ = v___x_1016_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___y_1018_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_x_1008_);
v___x_1021_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
v_x_1007_ = v_tail_1014_;
v_x_1008_ = v___x_1021_;
goto _start;
}
}
else
{
uint8_t v_tag_1025_; 
lean_del_object(v___x_1016_);
lean_dec(v_tail_1014_);
lean_dec(v_x_1008_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v___y_1018_, v_tag_1025_};
return _res;
}
}
}
else
{
lean_object* v___x_1011_; uint8_t v_tag_1012_; 
v___x_1011_ = l_List_reverse___redArg(v_x_1008_);
v_tag_1012_ = 0;
struct lean_results_1 _res = {v___x_1011_, v_tag_1012_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg___boxed(lean_object* v_x_1027_, lean_object* v_x_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(v_x_1027_, v_x_1028_, v___y_1029_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec(v___y_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(lean_object* v___y_1032_){
_start:
{
lean_object* v___x_1034_; lean_object* v_ngen_1035_; lean_object* v_namePrefix_1036_; lean_object* v_idx_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1067_; 
v___x_1034_ = lean_st_ref_get(v___y_1032_);
v_ngen_1035_ = lean_ctor_get(v___x_1034_, 2);
lean_inc_ref(v_ngen_1035_);
lean_dec(v___x_1034_);
v_namePrefix_1036_ = lean_ctor_get(v_ngen_1035_, 0);
v_idx_1037_ = lean_ctor_get(v_ngen_1035_, 1);
v_isSharedCheck_1067_ = !lean_is_exclusive(v_ngen_1035_);
if (v_isSharedCheck_1067_ == 0)
{
v___x_1039_ = v_ngen_1035_;
v_isShared_1040_ = v_isSharedCheck_1067_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_idx_1037_);
lean_inc(v_namePrefix_1036_);
lean_dec(v_ngen_1035_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1067_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v_r_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
lean_inc(v_idx_1037_);
lean_inc(v_namePrefix_1036_);
v_r_1041_ = l_Lean_Name_num___override(v_namePrefix_1036_, v_idx_1037_);
v___x_1042_ = lean_unsigned_to_nat(1u);
v___x_1043_ = lean_nat_add(v_idx_1037_, v___x_1042_);
lean_dec(v_idx_1037_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 1, v___x_1043_);
v___x_1045_ = v___x_1039_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_namePrefix_1036_);
lean_ctor_set(v_reuseFailAlloc_1066_, 1, v___x_1043_);
v___x_1045_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
lean_object* v___x_1046_; lean_object* v_env_1047_; lean_object* v_nextMacroScope_1048_; lean_object* v_auxDeclNGen_1049_; lean_object* v_traceState_1050_; lean_object* v_cache_1051_; lean_object* v_recordedDeps_1052_; lean_object* v_messages_1053_; lean_object* v_infoState_1054_; lean_object* v_snapshotTasks_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1064_; 
v___x_1046_ = lean_st_ref_take(v___y_1032_);
v_env_1047_ = lean_ctor_get(v___x_1046_, 0);
v_nextMacroScope_1048_ = lean_ctor_get(v___x_1046_, 1);
v_auxDeclNGen_1049_ = lean_ctor_get(v___x_1046_, 3);
v_traceState_1050_ = lean_ctor_get(v___x_1046_, 4);
v_cache_1051_ = lean_ctor_get(v___x_1046_, 5);
v_recordedDeps_1052_ = lean_ctor_get(v___x_1046_, 6);
v_messages_1053_ = lean_ctor_get(v___x_1046_, 7);
v_infoState_1054_ = lean_ctor_get(v___x_1046_, 8);
v_snapshotTasks_1055_ = lean_ctor_get(v___x_1046_, 9);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_1046_);
if (v_isSharedCheck_1064_ == 0)
{
lean_object* v_unused_1065_; 
v_unused_1065_ = lean_ctor_get(v___x_1046_, 2);
lean_dec(v_unused_1065_);
v___x_1057_ = v___x_1046_;
v_isShared_1058_ = v_isSharedCheck_1064_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_snapshotTasks_1055_);
lean_inc(v_infoState_1054_);
lean_inc(v_messages_1053_);
lean_inc(v_recordedDeps_1052_);
lean_inc(v_cache_1051_);
lean_inc(v_traceState_1050_);
lean_inc(v_auxDeclNGen_1049_);
lean_inc(v_nextMacroScope_1048_);
lean_inc(v_env_1047_);
lean_dec(v___x_1046_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1064_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
lean_ctor_set(v___x_1057_, 2, v___x_1045_);
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_env_1047_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v_nextMacroScope_1048_);
lean_ctor_set(v_reuseFailAlloc_1063_, 2, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1063_, 3, v_auxDeclNGen_1049_);
lean_ctor_set(v_reuseFailAlloc_1063_, 4, v_traceState_1050_);
lean_ctor_set(v_reuseFailAlloc_1063_, 5, v_cache_1051_);
lean_ctor_set(v_reuseFailAlloc_1063_, 6, v_recordedDeps_1052_);
lean_ctor_set(v_reuseFailAlloc_1063_, 7, v_messages_1053_);
lean_ctor_set(v_reuseFailAlloc_1063_, 8, v_infoState_1054_);
lean_ctor_set(v_reuseFailAlloc_1063_, 9, v_snapshotTasks_1055_);
v___x_1060_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
lean_object* v___x_1061_; uint8_t v_tag_1062_; 
v___x_1061_ = lean_st_ref_put(v___y_1032_, v___x_1060_);
v_tag_1062_ = 0;
struct lean_results_1 _res = {v_r_1041_, v_tag_1062_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg___boxed(lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v_res_1070_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(v___y_1068_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v___y_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___y_1078_; uint8_t v___y_1079_; uint8_t v_tag_1080_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(v___y_1076_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___y_1078_, v_tag_1080_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3___boxed(lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
return v_res_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExprAux___lam__1(lean_object* v_e_1089_, lean_object* v_args_1090_, lean_object* v_x_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v___x_1099_; uint8_t v___x_1100_; uint8_t v___x_1101_; uint8_t v___x_1102_; 
v___x_1099_ = l_Lean_mkAppN(v_e_1089_, v_args_1090_);
v___x_1100_ = 0;
v___x_1101_ = 1;
v___x_1102_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_args_1090_, v___x_1099_, v___x_1100_, v___x_1101_, v___x_1100_, v___x_1101_, v___x_1102_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__1___boxed(lean_object* v_e_1105_, lean_object* v_args_1106_, lean_object* v_x_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v_res_1115_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__1(v_e_1105_, v_args_1106_, v_x_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
v_res_1115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1115_, 0, _res.v0);
}
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec_ref(v_x_1107_);
lean_dec_ref(v_args_1106_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(lean_object* v_x_1116_, lean_object* v_x_1117_){
_start:
{
if (!lean_is_scalar(v_x_1117_))
{
lean_object* v_key_1118_; lean_object* v_value_1119_; lean_object* v_tail_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1143_; 
v_key_1118_ = lean_ctor_get(v_x_1117_, 0);
v_value_1119_ = lean_ctor_get(v_x_1117_, 1);
v_tail_1120_ = lean_ctor_get(v_x_1117_, 2);
v_isSharedCheck_1143_ = !lean_is_exclusive(v_x_1117_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1122_ = v_x_1117_;
v_isShared_1123_ = v_isSharedCheck_1143_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_tail_1120_);
lean_inc(v_value_1119_);
lean_inc(v_key_1118_);
lean_dec(v_x_1117_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1143_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1124_; uint64_t v___x_1125_; uint64_t v___x_1126_; uint64_t v___x_1127_; uint64_t v_fold_1128_; uint64_t v___x_1129_; uint64_t v___x_1130_; uint64_t v___x_1131_; size_t v___x_1132_; size_t v___x_1133_; size_t v___x_1134_; size_t v___x_1135_; size_t v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1139_; 
v___x_1124_ = lean_array_get_size(v_x_1116_);
v___x_1125_ = l_Lean_ExprStructEq_hash(v_key_1118_);
v___x_1126_ = 32ULL;
v___x_1127_ = lean_uint64_shift_right(v___x_1125_, v___x_1126_);
v_fold_1128_ = lean_uint64_xor(v___x_1125_, v___x_1127_);
v___x_1129_ = 16ULL;
v___x_1130_ = lean_uint64_shift_right(v_fold_1128_, v___x_1129_);
v___x_1131_ = lean_uint64_xor(v_fold_1128_, v___x_1130_);
v___x_1132_ = lean_uint64_to_usize(v___x_1131_);
v___x_1133_ = lean_usize_of_nat(v___x_1124_);
v___x_1134_ = ((size_t)1ULL);
v___x_1135_ = lean_usize_sub(v___x_1133_, v___x_1134_);
v___x_1136_ = lean_usize_land(v___x_1132_, v___x_1135_);
v___x_1137_ = lean_array_uget_borrowed(v_x_1116_, v___x_1136_);
lean_inc(v___x_1137_);
if (v_isShared_1123_ == 0)
{
lean_ctor_set(v___x_1122_, 2, v___x_1137_);
v___x_1139_ = v___x_1122_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v_key_1118_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v_value_1119_);
lean_ctor_set(v_reuseFailAlloc_1142_, 2, v___x_1137_);
v___x_1139_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
lean_object* v___x_1140_; 
v___x_1140_ = lean_array_uset(v_x_1116_, v___x_1136_, v___x_1139_);
v_x_1116_ = v___x_1140_;
v_x_1117_ = v_tail_1120_;
goto _start;
}
}
}
else
{
return v_x_1116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(lean_object* v_i_1144_, lean_object* v_source_1145_, lean_object* v_target_1146_){
_start:
{
lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1147_ = lean_array_get_size(v_source_1145_);
v___x_1148_ = lean_nat_dec_lt(v_i_1144_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_dec_ref(v_source_1145_);
lean_dec(v_i_1144_);
return v_target_1146_;
}
else
{
lean_object* v_xs_1149_; lean_object* v_es_1150_; lean_object* v___x_1151_; lean_object* v_source_1152_; lean_object* v_target_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v_xs_1149_ = lean_ensure_exclusive_array(v_source_1145_);
v_es_1150_ = lean_array_fget_borrowed(v_xs_1149_, v_i_1144_);
v___x_1151_ = lean_box(0);
v_source_1152_ = lean_array_fset_exclusive_no_dec(v_xs_1149_, v_i_1144_, v___x_1151_);
v_target_1153_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(v_target_1146_, v_es_1150_);
v___x_1154_ = lean_unsigned_to_nat(1u);
v___x_1155_ = lean_nat_add(v_i_1144_, v___x_1154_);
lean_dec(v_i_1144_);
v_i_1144_ = v___x_1155_;
v_source_1145_ = v_source_1152_;
v_target_1146_ = v_target_1153_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(lean_object* v_data_1157_){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v_nbuckets_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1158_ = lean_array_get_size(v_data_1157_);
v___x_1159_ = lean_unsigned_to_nat(2u);
v_nbuckets_1160_ = lean_nat_mul(v___x_1158_, v___x_1159_);
v___x_1161_ = lean_unsigned_to_nat(0u);
v___x_1162_ = lean_box(0);
v___x_1163_ = lean_mk_array(v_nbuckets_1160_, v___x_1162_);
v___x_1164_ = lean_array_propagate_mark(v_data_1157_, v___x_1163_);
v___x_1165_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(v___x_1161_, v_data_1157_, v___x_1164_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(lean_object* v_a_1166_, lean_object* v_b_1167_, lean_object* v_x_1168_){
_start:
{
if (!lean_is_scalar(v_x_1168_))
{
lean_object* v_key_1169_; lean_object* v_value_1170_; lean_object* v_tail_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1183_; 
v_key_1169_ = lean_ctor_get(v_x_1168_, 0);
v_value_1170_ = lean_ctor_get(v_x_1168_, 1);
v_tail_1171_ = lean_ctor_get(v_x_1168_, 2);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_x_1168_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1173_ = v_x_1168_;
v_isShared_1174_ = v_isSharedCheck_1183_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_tail_1171_);
lean_inc(v_value_1170_);
lean_inc(v_key_1169_);
lean_dec(v_x_1168_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1183_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Lean_ExprStructEq_beq(v_key_1169_, v_a_1166_);
if (v___x_1175_ == 0)
{
lean_object* v___x_1176_; lean_object* v___x_1178_; 
v___x_1176_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(v_a_1166_, v_b_1167_, v_tail_1171_);
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 2, v___x_1176_);
v___x_1178_ = v___x_1173_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_key_1169_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_value_1170_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
else
{
lean_object* v___x_1181_; 
lean_dec(v_value_1170_);
lean_dec(v_key_1169_);
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 1, v_b_1167_);
lean_ctor_set(v___x_1173_, 0, v_a_1166_);
v___x_1181_ = v___x_1173_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_a_1166_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v_b_1167_);
lean_ctor_set(v_reuseFailAlloc_1182_, 2, v_tail_1171_);
v___x_1181_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
return v___x_1181_;
}
}
}
}
else
{
lean_dec(v_b_1167_);
lean_dec_ref(v_a_1166_);
return v_x_1168_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(lean_object* v_a_1184_, lean_object* v_x_1185_){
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg___boxed(lean_object* v_a_1191_, lean_object* v_x_1192_){
_start:
{
uint8_t v_res_1193_; lean_object* v_r_1194_; 
v_res_1193_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(v_a_1191_, v_x_1192_);
lean_dec(v_x_1192_);
lean_dec_ref(v_a_1191_);
v_r_1194_ = lean_box(v_res_1193_);
return v_r_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(lean_object* v_m_1195_, lean_object* v_a_1196_, lean_object* v_b_1197_){
_start:
{
lean_object* v_size_1198_; lean_object* v_buckets_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1242_; 
v_size_1198_ = lean_ctor_get(v_m_1195_, 0);
v_buckets_1199_ = lean_ctor_get(v_m_1195_, 1);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_m_1195_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1201_ = v_m_1195_;
v_isShared_1202_ = v_isSharedCheck_1242_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_buckets_1199_);
lean_inc(v_size_1198_);
lean_dec(v_m_1195_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1242_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1203_; uint64_t v___x_1204_; uint64_t v___x_1205_; uint64_t v___x_1206_; uint64_t v_fold_1207_; uint64_t v___x_1208_; uint64_t v___x_1209_; uint64_t v___x_1210_; size_t v___x_1211_; size_t v___x_1212_; size_t v___x_1213_; size_t v___x_1214_; size_t v___x_1215_; lean_object* v_bkt_1216_; uint8_t v___x_1217_; 
v___x_1203_ = lean_array_get_size(v_buckets_1199_);
v___x_1204_ = l_Lean_ExprStructEq_hash(v_a_1196_);
v___x_1205_ = 32ULL;
v___x_1206_ = lean_uint64_shift_right(v___x_1204_, v___x_1205_);
v_fold_1207_ = lean_uint64_xor(v___x_1204_, v___x_1206_);
v___x_1208_ = 16ULL;
v___x_1209_ = lean_uint64_shift_right(v_fold_1207_, v___x_1208_);
v___x_1210_ = lean_uint64_xor(v_fold_1207_, v___x_1209_);
v___x_1211_ = lean_uint64_to_usize(v___x_1210_);
v___x_1212_ = lean_usize_of_nat(v___x_1203_);
v___x_1213_ = ((size_t)1ULL);
v___x_1214_ = lean_usize_sub(v___x_1212_, v___x_1213_);
v___x_1215_ = lean_usize_land(v___x_1211_, v___x_1214_);
v_bkt_1216_ = lean_array_uget_borrowed(v_buckets_1199_, v___x_1215_);
v___x_1217_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(v_a_1196_, v_bkt_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v_size_x27_1219_; lean_object* v___x_1220_; lean_object* v_buckets_x27_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1218_ = lean_unsigned_to_nat(1u);
v_size_x27_1219_ = lean_nat_add(v_size_1198_, v___x_1218_);
lean_dec(v_size_1198_);
lean_inc(v_bkt_1216_);
v___x_1220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1220_, 0, v_a_1196_);
lean_ctor_set(v___x_1220_, 1, v_b_1197_);
lean_ctor_set(v___x_1220_, 2, v_bkt_1216_);
v_buckets_x27_1221_ = lean_array_uset(v_buckets_1199_, v___x_1215_, v___x_1220_);
v___x_1222_ = lean_unsigned_to_nat(4u);
v___x_1223_ = lean_nat_mul(v_size_x27_1219_, v___x_1222_);
v___x_1224_ = lean_unsigned_to_nat(3u);
v___x_1225_ = lean_nat_div(v___x_1223_, v___x_1224_);
lean_dec(v___x_1223_);
v___x_1226_ = lean_array_get_size(v_buckets_x27_1221_);
v___x_1227_ = lean_nat_dec_le(v___x_1225_, v___x_1226_);
lean_dec(v___x_1225_);
if (v___x_1227_ == 0)
{
lean_object* v_val_1228_; lean_object* v___x_1230_; 
v_val_1228_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(v_buckets_x27_1221_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 1, v_val_1228_);
lean_ctor_set(v___x_1201_, 0, v_size_x27_1219_);
v___x_1230_ = v___x_1201_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_size_x27_1219_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_val_1228_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
else
{
lean_object* v___x_1233_; 
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 1, v_buckets_x27_1221_);
lean_ctor_set(v___x_1201_, 0, v_size_x27_1219_);
v___x_1233_ = v___x_1201_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_size_x27_1219_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v_buckets_x27_1221_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
else
{
lean_object* v___x_1235_; lean_object* v_buckets_x27_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1240_; 
lean_inc(v_bkt_1216_);
v___x_1235_ = lean_box(0);
v_buckets_x27_1236_ = lean_array_uset(v_buckets_1199_, v___x_1215_, v___x_1235_);
v___x_1237_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(v_a_1196_, v_b_1197_, v_bkt_1216_);
v___x_1238_ = lean_array_uset(v_buckets_x27_1236_, v___x_1215_, v___x_1237_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 1, v___x_1238_);
v___x_1240_ = v___x_1201_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_size_1198_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v___x_1238_);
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
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExprAux(lean_object* v_e_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
switch(lean_ptr_tag(v_e_1243_))
{
case 11:
{
lean_object* v_typeName_1251_; lean_object* v_idx_1252_; lean_object* v_struct_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v_typeName_1251_ = lean_ctor_get(v_e_1243_, 0);
v_idx_1252_ = lean_ctor_get(v_e_1243_, 1);
v_struct_1253_ = lean_ctor_get(v_e_1243_, 2);
lean_inc_ref(v_struct_1253_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_struct_1253_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
size_t v___x_1256_; size_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1256_ = lean_ptr_addr(v_struct_1253_);
v___x_1257_ = lean_ptr_addr(v___y_1254_);
v___x_1258_ = lean_usize_dec_eq(v___x_1256_, v___x_1257_);
if (v___x_1258_ == 0)
{
lean_object* v___x_1259_; uint8_t v_tag_1260_; 
lean_inc(v_idx_1252_);
lean_inc(v_typeName_1251_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1259_ = l_Lean_Expr_proj___override(v_typeName_1251_, v_idx_1252_, v___y_1254_);
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___x_1259_, v_tag_1260_};
return _res;
}
else
{
uint8_t v_tag_1261_; 
lean_dec(v___y_1254_);
v_tag_1261_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1261_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1243_, 3);
struct lean_results_1 _res = {v___y_1254_, v___y_1255_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_1262_; lean_object* v_binderType_1263_; lean_object* v_body_1264_; uint8_t v_binderInfo_1265_; lean_object* v___y_1266_; uint8_t v___y_1267_; 
v_binderName_1262_ = lean_ctor_get(v_e_1243_, 0);
v_binderType_1263_ = lean_ctor_get(v_e_1243_, 1);
v_body_1264_ = lean_ctor_get(v_e_1243_, 2);
v_binderInfo_1265_ = lean_ctor_get_uint8(v_e_1243_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1263_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_binderType_1263_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1266_ = _res.v0;
v___y_1267_ = _res.v1;
}
if (v___y_1267_ == 0)
{
lean_object* v___y_1268_; uint8_t v___y_1269_; 
lean_inc_ref(v_body_1264_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_body_1264_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
if (v___y_1269_ == 0)
{
size_t v___x_1270_; size_t v___x_1271_; uint8_t v___x_1272_; 
v___x_1270_ = lean_ptr_addr(v_binderType_1263_);
v___x_1271_ = lean_ptr_addr(v___y_1266_);
v___x_1272_ = lean_usize_dec_eq(v___x_1270_, v___x_1271_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; uint8_t v_tag_1274_; 
lean_inc(v_binderName_1262_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1273_ = l_Lean_Expr_forallE___override(v_binderName_1262_, v___y_1266_, v___y_1268_, v_binderInfo_1265_);
v_tag_1274_ = 0;
struct lean_results_1 _res = {v___x_1273_, v_tag_1274_};
return _res;
}
else
{
size_t v___x_1275_; size_t v___x_1276_; uint8_t v___x_1277_; 
v___x_1275_ = lean_ptr_addr(v_body_1264_);
v___x_1276_ = lean_ptr_addr(v___y_1268_);
v___x_1277_ = lean_usize_dec_eq(v___x_1275_, v___x_1276_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; uint8_t v_tag_1279_; 
lean_inc(v_binderName_1262_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1278_ = l_Lean_Expr_forallE___override(v_binderName_1262_, v___y_1266_, v___y_1268_, v_binderInfo_1265_);
v_tag_1279_ = 0;
struct lean_results_1 _res = {v___x_1278_, v_tag_1279_};
return _res;
}
else
{
uint8_t v___x_1280_; 
v___x_1280_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1265_, v_binderInfo_1265_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; uint8_t v_tag_1282_; 
lean_inc(v_binderName_1262_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1281_ = l_Lean_Expr_forallE___override(v_binderName_1262_, v___y_1266_, v___y_1268_, v_binderInfo_1265_);
v_tag_1282_ = 0;
struct lean_results_1 _res = {v___x_1281_, v_tag_1282_};
return _res;
}
else
{
uint8_t v_tag_1283_; 
lean_dec(v___y_1268_);
lean_dec(v___y_1266_);
v_tag_1283_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1283_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1266_);
lean_dec_ref_known(v_e_1243_, 3);
struct lean_results_1 _res = {v___y_1268_, v___y_1269_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1243_, 3);
struct lean_results_1 _res = {v___y_1266_, v___y_1267_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_1284_; lean_object* v_binderType_1285_; lean_object* v_body_1286_; uint8_t v_binderInfo_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
v_binderName_1284_ = lean_ctor_get(v_e_1243_, 0);
v_binderType_1285_ = lean_ctor_get(v_e_1243_, 1);
v_body_1286_ = lean_ctor_get(v_e_1243_, 2);
v_binderInfo_1287_ = lean_ctor_get_uint8(v_e_1243_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1285_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_binderType_1285_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
if (v___y_1289_ == 0)
{
lean_object* v___y_1290_; uint8_t v___y_1291_; 
lean_inc_ref(v_body_1286_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_body_1286_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
if (v___y_1291_ == 0)
{
size_t v___x_1292_; size_t v___x_1293_; uint8_t v___x_1294_; 
v___x_1292_ = lean_ptr_addr(v_binderType_1285_);
v___x_1293_ = lean_ptr_addr(v___y_1288_);
v___x_1294_ = lean_usize_dec_eq(v___x_1292_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; uint8_t v_tag_1296_; 
lean_inc(v_binderName_1284_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1295_ = l_Lean_Expr_lam___override(v_binderName_1284_, v___y_1288_, v___y_1290_, v_binderInfo_1287_);
v_tag_1296_ = 0;
struct lean_results_1 _res = {v___x_1295_, v_tag_1296_};
return _res;
}
else
{
size_t v___x_1297_; size_t v___x_1298_; uint8_t v___x_1299_; 
v___x_1297_ = lean_ptr_addr(v_body_1286_);
v___x_1298_ = lean_ptr_addr(v___y_1290_);
v___x_1299_ = lean_usize_dec_eq(v___x_1297_, v___x_1298_);
if (v___x_1299_ == 0)
{
lean_object* v___x_1300_; uint8_t v_tag_1301_; 
lean_inc(v_binderName_1284_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1300_ = l_Lean_Expr_lam___override(v_binderName_1284_, v___y_1288_, v___y_1290_, v_binderInfo_1287_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v___x_1300_, v_tag_1301_};
return _res;
}
else
{
uint8_t v___x_1302_; 
v___x_1302_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1287_, v_binderInfo_1287_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; uint8_t v_tag_1304_; 
lean_inc(v_binderName_1284_);
lean_dec_ref_known(v_e_1243_, 3);
v___x_1303_ = l_Lean_Expr_lam___override(v_binderName_1284_, v___y_1288_, v___y_1290_, v_binderInfo_1287_);
v_tag_1304_ = 0;
struct lean_results_1 _res = {v___x_1303_, v_tag_1304_};
return _res;
}
else
{
uint8_t v_tag_1305_; 
lean_dec(v___y_1290_);
lean_dec(v___y_1288_);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1305_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1288_);
lean_dec_ref_known(v_e_1243_, 3);
struct lean_results_1 _res = {v___y_1290_, v___y_1291_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1243_, 3);
struct lean_results_1 _res = {v___y_1288_, v___y_1289_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1306_; lean_object* v_type_1307_; lean_object* v_value_1308_; lean_object* v_body_1309_; uint8_t v_nondep_1310_; lean_object* v___y_1311_; uint8_t v___y_1312_; 
v_declName_1306_ = lean_ctor_get(v_e_1243_, 0);
v_type_1307_ = lean_ctor_get(v_e_1243_, 1);
v_value_1308_ = lean_ctor_get(v_e_1243_, 2);
v_body_1309_ = lean_ctor_get(v_e_1243_, 3);
v_nondep_1310_ = lean_ctor_get_uint8(v_e_1243_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1307_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_type_1307_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1311_ = _res.v0;
v___y_1312_ = _res.v1;
}
if (v___y_1312_ == 0)
{
lean_object* v___y_1313_; uint8_t v___y_1314_; 
lean_inc_ref(v_value_1308_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_value_1308_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1313_ = _res.v0;
v___y_1314_ = _res.v1;
}
if (v___y_1314_ == 0)
{
lean_object* v___y_1315_; uint8_t v___y_1316_; 
lean_inc_ref(v_body_1309_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_body_1309_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1315_ = _res.v0;
v___y_1316_ = _res.v1;
}
if (v___y_1316_ == 0)
{
size_t v___x_1317_; size_t v___x_1318_; uint8_t v___x_1319_; 
v___x_1317_ = lean_ptr_addr(v_type_1307_);
v___x_1318_ = lean_ptr_addr(v___y_1311_);
v___x_1319_ = lean_usize_dec_eq(v___x_1317_, v___x_1318_);
if (v___x_1319_ == 0)
{
lean_object* v___x_1320_; uint8_t v_tag_1321_; 
lean_inc(v_declName_1306_);
lean_dec_ref_known(v_e_1243_, 4);
v___x_1320_ = l_Lean_Expr_letE___override(v_declName_1306_, v___y_1311_, v___y_1313_, v___y_1315_, v_nondep_1310_);
v_tag_1321_ = 0;
struct lean_results_1 _res = {v___x_1320_, v_tag_1321_};
return _res;
}
else
{
size_t v___x_1322_; size_t v___x_1323_; uint8_t v___x_1324_; 
v___x_1322_ = lean_ptr_addr(v_value_1308_);
v___x_1323_ = lean_ptr_addr(v___y_1313_);
v___x_1324_ = lean_usize_dec_eq(v___x_1322_, v___x_1323_);
if (v___x_1324_ == 0)
{
lean_object* v___x_1325_; uint8_t v_tag_1326_; 
lean_inc(v_declName_1306_);
lean_dec_ref_known(v_e_1243_, 4);
v___x_1325_ = l_Lean_Expr_letE___override(v_declName_1306_, v___y_1311_, v___y_1313_, v___y_1315_, v_nondep_1310_);
v_tag_1326_ = 0;
struct lean_results_1 _res = {v___x_1325_, v_tag_1326_};
return _res;
}
else
{
size_t v___x_1327_; size_t v___x_1328_; uint8_t v___x_1329_; 
v___x_1327_ = lean_ptr_addr(v_body_1309_);
v___x_1328_ = lean_ptr_addr(v___y_1315_);
v___x_1329_ = lean_usize_dec_eq(v___x_1327_, v___x_1328_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1330_; uint8_t v_tag_1331_; 
lean_inc(v_declName_1306_);
lean_dec_ref_known(v_e_1243_, 4);
v___x_1330_ = l_Lean_Expr_letE___override(v_declName_1306_, v___y_1311_, v___y_1313_, v___y_1315_, v_nondep_1310_);
v_tag_1331_ = 0;
struct lean_results_1 _res = {v___x_1330_, v_tag_1331_};
return _res;
}
else
{
uint8_t v_tag_1332_; 
lean_dec(v___y_1315_);
lean_dec(v___y_1313_);
lean_dec(v___y_1311_);
v_tag_1332_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1332_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1313_);
lean_dec(v___y_1311_);
lean_dec_ref_known(v_e_1243_, 4);
struct lean_results_1 _res = {v___y_1315_, v___y_1316_};
return _res;
}
}
else
{
lean_dec(v___y_1311_);
lean_dec_ref_known(v_e_1243_, 4);
struct lean_results_1 _res = {v___y_1313_, v___y_1314_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1243_, 4);
struct lean_results_1 _res = {v___y_1311_, v___y_1312_};
return _res;
}
}
case 5:
{
lean_object* v_fn_1333_; lean_object* v_arg_1334_; lean_object* v___y_1335_; uint8_t v___y_1336_; 
v_fn_1333_ = lean_ctor_get(v_e_1243_, 0);
v_arg_1334_ = lean_ctor_get(v_e_1243_, 1);
lean_inc_ref(v_fn_1333_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_fn_1333_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
if (v___y_1336_ == 0)
{
lean_object* v___y_1337_; uint8_t v___y_1338_; 
lean_inc_ref(v_arg_1334_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_arg_1334_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
size_t v___x_1339_; size_t v___x_1340_; uint8_t v___x_1341_; 
v___x_1339_ = lean_ptr_addr(v_fn_1333_);
v___x_1340_ = lean_ptr_addr(v___y_1335_);
v___x_1341_ = lean_usize_dec_eq(v___x_1339_, v___x_1340_);
if (v___x_1341_ == 0)
{
lean_object* v___x_1342_; uint8_t v_tag_1343_; 
lean_dec_ref_known(v_e_1243_, 2);
v___x_1342_ = l_Lean_Expr_app___override(v___y_1335_, v___y_1337_);
v_tag_1343_ = 0;
struct lean_results_1 _res = {v___x_1342_, v_tag_1343_};
return _res;
}
else
{
size_t v___x_1344_; size_t v___x_1345_; uint8_t v___x_1346_; 
v___x_1344_ = lean_ptr_addr(v_arg_1334_);
v___x_1345_ = lean_ptr_addr(v___y_1337_);
v___x_1346_ = lean_usize_dec_eq(v___x_1344_, v___x_1345_);
if (v___x_1346_ == 0)
{
lean_object* v___x_1347_; uint8_t v_tag_1348_; 
lean_dec_ref_known(v_e_1243_, 2);
v___x_1347_ = l_Lean_Expr_app___override(v___y_1335_, v___y_1337_);
v_tag_1348_ = 0;
struct lean_results_1 _res = {v___x_1347_, v_tag_1348_};
return _res;
}
else
{
uint8_t v_tag_1349_; 
lean_dec(v___y_1337_);
lean_dec(v___y_1335_);
v_tag_1349_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1349_};
return _res;
}
}
}
else
{
lean_dec(v___y_1335_);
lean_dec_ref_known(v_e_1243_, 2);
struct lean_results_1 _res = {v___y_1337_, v___y_1338_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1243_, 2);
struct lean_results_1 _res = {v___y_1335_, v___y_1336_};
return _res;
}
}
case 10:
{
lean_object* v_data_1350_; lean_object* v_expr_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
v_data_1350_ = lean_ctor_get(v_e_1243_, 0);
v_expr_1351_ = lean_ctor_get(v_e_1243_, 1);
lean_inc_ref(v_expr_1351_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_expr_1351_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
size_t v___x_1354_; size_t v___x_1355_; uint8_t v___x_1356_; 
v___x_1354_ = lean_ptr_addr(v_expr_1351_);
v___x_1355_ = lean_ptr_addr(v___y_1352_);
v___x_1356_ = lean_usize_dec_eq(v___x_1354_, v___x_1355_);
if (v___x_1356_ == 0)
{
lean_object* v___x_1357_; uint8_t v_tag_1358_; 
lean_inc(v_data_1350_);
lean_dec_ref_known(v_e_1243_, 2);
v___x_1357_ = l_Lean_Expr_mdata___override(v_data_1350_, v___y_1352_);
v_tag_1358_ = 0;
struct lean_results_1 _res = {v___x_1357_, v_tag_1358_};
return _res;
}
else
{
uint8_t v_tag_1359_; 
lean_dec(v___y_1352_);
v_tag_1359_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1359_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1243_, 2);
struct lean_results_1 _res = {v___y_1352_, v___y_1353_};
return _res;
}
}
case 3:
{
lean_object* v_u_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
v_u_1360_ = lean_ctor_get(v_e_1243_, 0);
lean_inc(v_u_1360_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectLevel___redArg(v_u_1360_, v_a_1245_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
size_t v___x_1363_; size_t v___x_1364_; uint8_t v___x_1365_; 
v___x_1363_ = lean_ptr_addr(v_u_1360_);
v___x_1364_ = lean_ptr_addr(v___y_1361_);
v___x_1365_ = lean_usize_dec_eq(v___x_1363_, v___x_1364_);
if (v___x_1365_ == 0)
{
lean_object* v___x_1366_; uint8_t v_tag_1367_; 
lean_dec_ref_known(v_e_1243_, 1);
v___x_1366_ = l_Lean_Expr_sort___override(v___y_1361_);
v_tag_1367_ = 0;
struct lean_results_1 _res = {v___x_1366_, v_tag_1367_};
return _res;
}
else
{
uint8_t v_tag_1368_; 
lean_dec(v___y_1361_);
v_tag_1368_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1368_};
return _res;
}
}
else
{
uint8_t v_tag_1369_; 
lean_dec_ref_known(v_e_1243_, 1);
v_tag_1369_ = 1;
struct lean_results_1 _res = {v___y_1361_, v_tag_1369_};
return _res;
}
}
case 4:
{
lean_object* v_declName_1370_; lean_object* v_us_1371_; lean_object* v___x_1372_; lean_object* v___y_1373_; uint8_t v___y_1374_; 
v_declName_1370_ = lean_ctor_get(v_e_1243_, 0);
v_us_1371_ = lean_ctor_get(v_e_1243_, 1);
v___x_1372_ = lean_box(0);
lean_inc(v_us_1371_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(v_us_1371_, v___x_1372_, v_a_1245_);
v___y_1373_ = _res.v0;
v___y_1374_ = _res.v1;
}
if (v___y_1374_ == 0)
{
uint8_t v___x_1375_; 
v___x_1375_ = l_ptrEqList___redArg(v_us_1371_, v___y_1373_);
if (v___x_1375_ == 0)
{
lean_object* v___x_1376_; uint8_t v_tag_1377_; 
lean_inc(v_declName_1370_);
lean_dec_ref_known(v_e_1243_, 2);
v___x_1376_ = l_Lean_Expr_const___override(v_declName_1370_, v___y_1373_);
v_tag_1377_ = 0;
struct lean_results_1 _res = {v___x_1376_, v_tag_1377_};
return _res;
}
else
{
uint8_t v_tag_1378_; 
lean_dec(v___y_1373_);
v_tag_1378_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1378_};
return _res;
}
}
else
{
uint8_t v_tag_1379_; 
lean_dec_ref_known(v_e_1243_, 2);
v_tag_1379_ = 1;
struct lean_results_1 _res = {v___y_1373_, v_tag_1379_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_1380_; lean_object* v___f_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
v_mvarId_1380_ = lean_ctor_get(v_e_1243_, 0);
lean_inc_ref(v_e_1243_);
v___f_1381_ = lean_alloc_closure((void*)(l_Lean_Meta_Closure_collectExprAux___lam__1___boxed), 10, 1);
lean_closure_set(v___f_1381_, 0, v_e_1243_);
lean_inc(v_mvarId_1380_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1380_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
lean_object* v_type_1384_; lean_object* v___y_1385_; uint8_t v___y_1386_; 
v_type_1384_ = lean_ctor_get(v___y_1382_, 2);
lean_inc_ref_n(v_type_1384_, 2);
lean_dec(v___y_1382_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_preprocess(v_type_1384_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___y_1387_; uint8_t v___y_1388_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v___y_1385_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
if (v___y_1388_ == 0)
{
lean_object* v___y_1389_; uint8_t v___y_1390_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1389_ = _res.v0;
v___y_1390_ = _res.v1;
}
if (v___y_1390_ == 0)
{
lean_object* v___y_1391_; uint8_t v___y_1392_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkNextUserName___redArg(v_a_1245_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
if (v___y_1392_ == 0)
{
lean_object* v_e_x27_1394_; lean_object* v___y_1395_; lean_object* v___y_1425_; uint8_t v___y_1426_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(v_mvarId_1380_, v_a_1247_);
v___y_1425_ = _res.v0;
v___y_1426_ = _res.v1;
}
if (v___y_1426_ == 0)
{
if (lean_obj_tag(v___y_1425_) == 1)
{
lean_object* v_val_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1439_; 
lean_dec_ref_known(v_e_1243_, 1);
v_val_1427_ = lean_ctor_get(v___y_1425_, 0);
v_isSharedCheck_1439_ = !lean_is_exclusive(v___y_1425_);
if (v_isSharedCheck_1439_ == 0)
{
v___x_1429_ = v___y_1425_;
v_isShared_1430_ = v_isSharedCheck_1439_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_val_1427_);
lean_dec(v___y_1425_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1439_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v_fvars_1431_; lean_object* v___x_1432_; lean_object* v___x_1434_; 
v_fvars_1431_ = lean_ctor_get(v_val_1427_, 0);
lean_inc_ref(v_fvars_1431_);
lean_dec(v_val_1427_);
v___x_1432_ = lean_array_get_size(v_fvars_1431_);
lean_dec_ref(v_fvars_1431_);
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 0, v___x_1432_);
v___x_1434_ = v___x_1429_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v___x_1432_);
v___x_1434_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
uint8_t v___x_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; 
v___x_1435_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(v_type_1384_, v___x_1434_, v___f_1381_, v___x_1435_, v___x_1435_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
if (v___y_1437_ == 0)
{
v_e_x27_1394_ = v___y_1436_;
v___y_1395_ = v_a_1245_;
goto v___jp_1393_;
}
else
{
lean_dec(v___y_1391_);
lean_dec(v___y_1389_);
lean_dec(v___y_1387_);
struct lean_results_1 _res = {v___y_1436_, v___y_1437_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1425_);
lean_dec_ref(v_type_1384_);
lean_dec_ref(v___f_1381_);
v_e_x27_1394_ = v_e_1243_;
v___y_1395_ = v_a_1245_;
goto v___jp_1393_;
}
}
else
{
uint8_t v_tag_1440_; 
lean_dec(v___y_1391_);
lean_dec(v___y_1389_);
lean_dec(v___y_1387_);
lean_dec_ref(v_type_1384_);
lean_dec_ref(v___f_1381_);
lean_dec_ref_known(v_e_1243_, 1);
v_tag_1440_ = 1;
struct lean_results_1 _res = {v___y_1425_, v_tag_1440_};
return _res;
}
v___jp_1393_:
{
lean_object* v___x_1396_; lean_object* v_visitedLevel_1397_; lean_object* v_visitedExpr_1398_; lean_object* v_levelParams_1399_; lean_object* v_nextLevelIdx_1400_; lean_object* v_levelArgs_1401_; lean_object* v_newLocalDecls_1402_; lean_object* v_newLocalDeclsForMVars_1403_; lean_object* v_newLetDecls_1404_; lean_object* v_nextExprIdx_1405_; lean_object* v_exprMVarArgs_1406_; lean_object* v_exprFVarArgs_1407_; lean_object* v_toProcess_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1424_; 
v___x_1396_ = lean_st_ref_take(v___y_1395_);
v_visitedLevel_1397_ = lean_ctor_get(v___x_1396_, 0);
v_visitedExpr_1398_ = lean_ctor_get(v___x_1396_, 1);
v_levelParams_1399_ = lean_ctor_get(v___x_1396_, 2);
v_nextLevelIdx_1400_ = lean_ctor_get(v___x_1396_, 3);
v_levelArgs_1401_ = lean_ctor_get(v___x_1396_, 4);
v_newLocalDecls_1402_ = lean_ctor_get(v___x_1396_, 5);
v_newLocalDeclsForMVars_1403_ = lean_ctor_get(v___x_1396_, 6);
v_newLetDecls_1404_ = lean_ctor_get(v___x_1396_, 7);
v_nextExprIdx_1405_ = lean_ctor_get(v___x_1396_, 8);
v_exprMVarArgs_1406_ = lean_ctor_get(v___x_1396_, 9);
v_exprFVarArgs_1407_ = lean_ctor_get(v___x_1396_, 10);
v_toProcess_1408_ = lean_ctor_get(v___x_1396_, 11);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1410_ = v___x_1396_;
v_isShared_1411_ = v_isSharedCheck_1424_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_toProcess_1408_);
lean_inc(v_exprFVarArgs_1407_);
lean_inc(v_exprMVarArgs_1406_);
lean_inc(v_nextExprIdx_1405_);
lean_inc(v_newLetDecls_1404_);
lean_inc(v_newLocalDeclsForMVars_1403_);
lean_inc(v_newLocalDecls_1402_);
lean_inc(v_levelArgs_1401_);
lean_inc(v_nextLevelIdx_1400_);
lean_inc(v_levelParams_1399_);
lean_inc(v_visitedExpr_1398_);
lean_inc(v_visitedLevel_1397_);
lean_dec(v___x_1396_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1424_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v___x_1412_; uint8_t v___x_1413_; uint8_t v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
v___x_1412_ = lean_unsigned_to_nat(0u);
v___x_1413_ = 0;
v___x_1414_ = 0;
lean_inc(v___y_1389_);
v___x_1415_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1415_, 0, v___x_1412_);
lean_ctor_set(v___x_1415_, 1, v___y_1389_);
lean_ctor_set(v___x_1415_, 2, v___y_1391_);
lean_ctor_set(v___x_1415_, 3, v___y_1387_);
lean_ctor_set_uint8(v___x_1415_, sizeof(void*)*4, v___x_1413_);
lean_ctor_set_uint8(v___x_1415_, sizeof(void*)*4 + 1, v___x_1414_);
v___x_1416_ = lean_array_push(v_newLocalDeclsForMVars_1403_, v___x_1415_);
v___x_1417_ = lean_array_push(v_exprMVarArgs_1406_, v_e_x27_1394_);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 9, v___x_1417_);
lean_ctor_set(v___x_1410_, 6, v___x_1416_);
v___x_1419_ = v___x_1410_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v_visitedLevel_1397_);
lean_ctor_set(v_reuseFailAlloc_1423_, 1, v_visitedExpr_1398_);
lean_ctor_set(v_reuseFailAlloc_1423_, 2, v_levelParams_1399_);
lean_ctor_set(v_reuseFailAlloc_1423_, 3, v_nextLevelIdx_1400_);
lean_ctor_set(v_reuseFailAlloc_1423_, 4, v_levelArgs_1401_);
lean_ctor_set(v_reuseFailAlloc_1423_, 5, v_newLocalDecls_1402_);
lean_ctor_set(v_reuseFailAlloc_1423_, 6, v___x_1416_);
lean_ctor_set(v_reuseFailAlloc_1423_, 7, v_newLetDecls_1404_);
lean_ctor_set(v_reuseFailAlloc_1423_, 8, v_nextExprIdx_1405_);
lean_ctor_set(v_reuseFailAlloc_1423_, 9, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1423_, 10, v_exprFVarArgs_1407_);
lean_ctor_set(v_reuseFailAlloc_1423_, 11, v_toProcess_1408_);
v___x_1419_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; uint8_t v_tag_1422_; 
v___x_1420_ = lean_st_ref_put(v___y_1395_, v___x_1419_);
v___x_1421_ = l_Lean_mkFVar(v___y_1389_);
v_tag_1422_ = 0;
struct lean_results_1 _res = {v___x_1421_, v_tag_1422_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1441_; 
lean_dec(v___y_1389_);
lean_dec(v___y_1387_);
lean_dec_ref(v_type_1384_);
lean_dec_ref(v___f_1381_);
lean_dec_ref_known(v_e_1243_, 1);
v_tag_1441_ = 1;
struct lean_results_1 _res = {v___y_1391_, v_tag_1441_};
return _res;
}
}
else
{
uint8_t v_tag_1442_; 
lean_dec(v___y_1387_);
lean_dec_ref(v_type_1384_);
lean_dec_ref(v___f_1381_);
lean_dec_ref_known(v_e_1243_, 1);
v_tag_1442_ = 1;
struct lean_results_1 _res = {v___y_1389_, v_tag_1442_};
return _res;
}
}
else
{
lean_dec_ref(v_type_1384_);
lean_dec_ref(v___f_1381_);
lean_dec_ref_known(v_e_1243_, 1);
struct lean_results_1 _res = {v___y_1387_, v___y_1388_};
return _res;
}
}
else
{
lean_dec_ref(v_type_1384_);
lean_dec_ref(v___f_1381_);
lean_dec_ref_known(v_e_1243_, 1);
struct lean_results_1 _res = {v___y_1385_, v___y_1386_};
return _res;
}
}
else
{
uint8_t v_tag_1443_; 
lean_dec_ref(v___f_1381_);
lean_dec_ref_known(v_e_1243_, 1);
v_tag_1443_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1443_};
return _res;
}
}
case 1:
{
lean_object* v_fvarId_1444_; lean_object* v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; uint8_t v___x_1461_; lean_object* v___y_1462_; uint8_t v___y_1463_; 
v_fvarId_1444_ = lean_ctor_get(v_e_1243_, 0);
lean_inc_n(v_fvarId_1444_, 2);
lean_dec_ref_known(v_e_1243_, 1);
v___x_1461_ = 0;
{
struct lean_results_1 _res = l_Lean_FVarId_getValue_x3f___redArg(v_fvarId_1444_, v___x_1461_, v_a_1246_, v_a_1248_, v_a_1249_);
v___y_1462_ = _res.v0;
v___y_1463_ = _res.v1;
}
if (v___y_1463_ == 0)
{
uint8_t v_zetaDelta_1464_; 
v_zetaDelta_1464_ = lean_ctor_get_uint8(v_a_1244_, 0);
if (v_zetaDelta_1464_ == 1)
{
if (lean_obj_tag(v___y_1462_) == 1)
{
lean_object* v_val_1465_; lean_object* v___y_1466_; uint8_t v___y_1467_; 
lean_dec(v_fvarId_1444_);
v_val_1465_ = lean_ctor_get(v___y_1462_, 0);
lean_inc(v_val_1465_);
lean_dec_ref_known(v___y_1462_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_preprocess(v_val_1465_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v___y_1466_ = _res.v0;
v___y_1467_ = _res.v1;
}
if (v___y_1467_ == 0)
{
return l_Lean_Meta_Closure_collectExprAux___lam__0(v___y_1466_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
}
else
{
struct lean_results_1 _res = {v___y_1466_, v___y_1467_};
return _res;
}
}
else
{
lean_dec(v___y_1462_);
v___y_1446_ = v_a_1244_;
v___y_1447_ = v_a_1245_;
v___y_1448_ = v_a_1246_;
v___y_1449_ = v_a_1247_;
v___y_1450_ = v_a_1248_;
v___y_1451_ = v_a_1249_;
goto v___jp_1445_;
}
}
else
{
lean_dec(v___y_1462_);
v___y_1446_ = v_a_1244_;
v___y_1447_ = v_a_1245_;
v___y_1448_ = v_a_1246_;
v___y_1449_ = v_a_1247_;
v___y_1450_ = v_a_1248_;
v___y_1451_ = v_a_1249_;
goto v___jp_1445_;
}
}
else
{
uint8_t v_tag_1470_; 
lean_dec(v_fvarId_1444_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1462_, v_tag_1470_};
return _res;
}
v___jp_1445_:
{
lean_object* v___y_1452_; uint8_t v___y_1453_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
lean_object* v___x_1454_; lean_object* v___y_1455_; uint8_t v___y_1456_; 
lean_inc(v___y_1452_);
v___x_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1454_, 0, v_fvarId_1444_);
lean_ctor_set(v___x_1454_, 1, v___y_1452_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushToProcess___redArg(v___x_1454_, v___y_1447_);
v___y_1455_ = _res.v0;
v___y_1456_ = _res.v1;
}
if (v___y_1456_ == 0)
{
lean_object* v___x_1457_; uint8_t v_tag_1458_; 
lean_dec(v___y_1455_);
v___x_1457_ = l_Lean_mkFVar(v___y_1452_);
v_tag_1458_ = 0;
struct lean_results_1 _res = {v___x_1457_, v_tag_1458_};
return _res;
}
else
{
uint8_t v_tag_1459_; 
lean_dec(v___y_1452_);
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___y_1455_, v_tag_1459_};
return _res;
}
}
else
{
uint8_t v_tag_1460_; 
lean_dec(v_fvarId_1444_);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1460_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_1471_; 
v_tag_1471_ = 0;
struct lean_results_1 _res = {v_e_1243_, v_tag_1471_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExprAux___lam__0(lean_object* v_e_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
uint8_t v___x_1511_; 
v___x_1511_ = l_Lean_Expr_hasLevelParam(v_e_1472_);
if (v___x_1511_ == 0)
{
uint8_t v___x_1512_; 
v___x_1512_ = l_Lean_Expr_hasFVar(v_e_1472_);
if (v___x_1512_ == 0)
{
uint8_t v___x_1513_; 
v___x_1513_ = l_Lean_Expr_hasMVar(v_e_1472_);
if (v___x_1513_ == 0)
{
uint8_t v_tag_1514_; 
v_tag_1514_ = 0;
struct lean_results_1 _res = {v_e_1472_, v_tag_1514_};
return _res;
}
else
{
goto v___jp_1480_;
}
}
else
{
goto v___jp_1480_;
}
}
else
{
goto v___jp_1480_;
}
v___jp_1480_:
{
lean_object* v___x_1481_; lean_object* v_visitedExpr_1482_; lean_object* v___x_1483_; 
v___x_1481_ = lean_st_ref_get(v___y_1474_);
v_visitedExpr_1482_ = lean_ctor_get(v___x_1481_, 1);
lean_inc_ref(v_visitedExpr_1482_);
lean_dec(v___x_1481_);
v___x_1483_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_visitedExpr_1482_, v_e_1472_);
lean_dec_ref(v_visitedExpr_1482_);
if (!lean_is_scalar(v___x_1483_))
{
lean_object* v_val_1509_; uint8_t v_tag_1510_; 
lean_dec_ref(v_e_1472_);
v_val_1509_ = lean_ctor_get(v___x_1483_, 0);
lean_inc(v_val_1509_);
lean_dec_ref_known(v___x_1483_, 1);
v_tag_1510_ = 0;
struct lean_results_1 _res = {v_val_1509_, v_tag_1510_};
return _res;
}
else
{
lean_object* v___y_1484_; uint8_t v___y_1485_; 
lean_inc_ref(v_e_1472_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux(v_e_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
v___y_1484_ = _res.v0;
v___y_1485_ = _res.v1;
}
if (v___y_1485_ == 0)
{
lean_object* v___x_1486_; lean_object* v_visitedLevel_1487_; lean_object* v_visitedExpr_1488_; lean_object* v_levelParams_1489_; lean_object* v_nextLevelIdx_1490_; lean_object* v_levelArgs_1491_; lean_object* v_newLocalDecls_1492_; lean_object* v_newLocalDeclsForMVars_1493_; lean_object* v_newLetDecls_1494_; lean_object* v_nextExprIdx_1495_; lean_object* v_exprMVarArgs_1496_; lean_object* v_exprFVarArgs_1497_; lean_object* v_toProcess_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1508_; 
v___x_1486_ = lean_st_ref_take(v___y_1474_);
v_visitedLevel_1487_ = lean_ctor_get(v___x_1486_, 0);
v_visitedExpr_1488_ = lean_ctor_get(v___x_1486_, 1);
v_levelParams_1489_ = lean_ctor_get(v___x_1486_, 2);
v_nextLevelIdx_1490_ = lean_ctor_get(v___x_1486_, 3);
v_levelArgs_1491_ = lean_ctor_get(v___x_1486_, 4);
v_newLocalDecls_1492_ = lean_ctor_get(v___x_1486_, 5);
v_newLocalDeclsForMVars_1493_ = lean_ctor_get(v___x_1486_, 6);
v_newLetDecls_1494_ = lean_ctor_get(v___x_1486_, 7);
v_nextExprIdx_1495_ = lean_ctor_get(v___x_1486_, 8);
v_exprMVarArgs_1496_ = lean_ctor_get(v___x_1486_, 9);
v_exprFVarArgs_1497_ = lean_ctor_get(v___x_1486_, 10);
v_toProcess_1498_ = lean_ctor_get(v___x_1486_, 11);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1500_ = v___x_1486_;
v_isShared_1501_ = v_isSharedCheck_1508_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_toProcess_1498_);
lean_inc(v_exprFVarArgs_1497_);
lean_inc(v_exprMVarArgs_1496_);
lean_inc(v_nextExprIdx_1495_);
lean_inc(v_newLetDecls_1494_);
lean_inc(v_newLocalDeclsForMVars_1493_);
lean_inc(v_newLocalDecls_1492_);
lean_inc(v_levelArgs_1491_);
lean_inc(v_nextLevelIdx_1490_);
lean_inc(v_levelParams_1489_);
lean_inc(v_visitedExpr_1488_);
lean_inc(v_visitedLevel_1487_);
lean_dec(v___x_1486_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1508_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
lean_inc(v___y_1484_);
v___x_1502_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(v_visitedExpr_1488_, v_e_1472_, v___y_1484_);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 1, v___x_1502_);
v___x_1504_ = v___x_1500_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_visitedLevel_1487_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1507_, 2, v_levelParams_1489_);
lean_ctor_set(v_reuseFailAlloc_1507_, 3, v_nextLevelIdx_1490_);
lean_ctor_set(v_reuseFailAlloc_1507_, 4, v_levelArgs_1491_);
lean_ctor_set(v_reuseFailAlloc_1507_, 5, v_newLocalDecls_1492_);
lean_ctor_set(v_reuseFailAlloc_1507_, 6, v_newLocalDeclsForMVars_1493_);
lean_ctor_set(v_reuseFailAlloc_1507_, 7, v_newLetDecls_1494_);
lean_ctor_set(v_reuseFailAlloc_1507_, 8, v_nextExprIdx_1495_);
lean_ctor_set(v_reuseFailAlloc_1507_, 9, v_exprMVarArgs_1496_);
lean_ctor_set(v_reuseFailAlloc_1507_, 10, v_exprFVarArgs_1497_);
lean_ctor_set(v_reuseFailAlloc_1507_, 11, v_toProcess_1498_);
v___x_1504_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1505_; uint8_t v_tag_1506_; 
v___x_1505_ = lean_st_ref_put(v___y_1474_, v___x_1504_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v___y_1484_, v_tag_1506_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_1472_);
struct lean_results_1 _res = {v___y_1484_, v___y_1485_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__0___boxed(lean_object* v_e_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v_res_1523_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux___lam__0(v_e_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___boxed(lean_object* v_e_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_){
_start:
{
lean_object* v_res_1532_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux(v_e_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_);
v_res_1532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1532_, 0, _res.v0);
}
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
lean_dec(v_a_1526_);
lean_dec_ref(v_a_1525_);
return v_res_1532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0(lean_object* v_00_u03b2_1533_, lean_object* v_m_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_m_1534_, v_a_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___boxed(lean_object* v_00_u03b2_1537_, lean_object* v_m_1538_, lean_object* v_a_1539_){
_start:
{
lean_object* v_res_1540_; 
v_res_1540_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0(v_00_u03b2_1537_, v_m_1538_, v_a_1539_);
lean_dec_ref(v_a_1539_);
lean_dec_ref(v_m_1538_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1(lean_object* v_00_u03b2_1541_, lean_object* v_m_1542_, lean_object* v_a_1543_, lean_object* v_b_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(v_m_1542_, v_a_1543_, v_b_1544_);
return v___x_1545_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2(lean_object* v_x_1546_, lean_object* v_x_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
return l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(v_x_1546_, v_x_1547_, v___y_1549_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___boxed(lean_object* v_x_1557_, lean_object* v_x_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2(v_x_1557_, v_x_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7(lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(v___y_1572_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___boxed(lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7(v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
v_res_1583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1583_, 0, _res.v0);
}
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0(lean_object* v_00_u03b2_1584_, lean_object* v_a_1585_, lean_object* v_x_1586_){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(v_a_1585_, v_x_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1588_, lean_object* v_a_1589_, lean_object* v_x_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0(v_00_u03b2_1588_, v_a_1589_, v_x_1590_);
lean_dec(v_x_1590_);
lean_dec_ref(v_a_1589_);
return v_res_1591_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2(lean_object* v_00_u03b2_1592_, lean_object* v_a_1593_, lean_object* v_x_1594_){
_start:
{
uint8_t v___x_1595_; 
v___x_1595_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(v_a_1593_, v_x_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1596_, lean_object* v_a_1597_, lean_object* v_x_1598_){
_start:
{
uint8_t v_res_1599_; lean_object* v_r_1600_; 
v_res_1599_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2(v_00_u03b2_1596_, v_a_1597_, v_x_1598_);
lean_dec(v_x_1598_);
lean_dec_ref(v_a_1597_);
v_r_1600_ = lean_box(v_res_1599_);
return v_r_1600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3(lean_object* v_00_u03b2_1601_, lean_object* v_data_1602_){
_start:
{
lean_object* v___x_1603_; 
v___x_1603_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(v_data_1602_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4(lean_object* v_00_u03b2_1604_, lean_object* v_a_1605_, lean_object* v_b_1606_, lean_object* v_x_1607_){
_start:
{
lean_object* v___x_1608_; 
v___x_1608_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(v_a_1605_, v_b_1606_, v_x_1607_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1609_, lean_object* v_i_1610_, lean_object* v_source_1611_, lean_object* v_target_1612_){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(v_i_1610_, v_source_1611_, v_target_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_1614_, lean_object* v_x_1615_, lean_object* v_x_1616_){
_start:
{
lean_object* v___x_1617_; 
v___x_1617_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(v_x_1615_, v_x_1616_);
return v___x_1617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_collectExpr(lean_object* v_e_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_){
_start:
{
lean_object* v___y_1626_; uint8_t v___y_1627_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_preprocess(v_e_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_);
v___y_1626_ = _res.v0;
v___y_1627_ = _res.v1;
}
if (v___y_1627_ == 0)
{
uint8_t v___x_1659_; 
v___x_1659_ = l_Lean_Expr_hasLevelParam(v___y_1626_);
if (v___x_1659_ == 0)
{
uint8_t v___x_1660_; 
v___x_1660_ = l_Lean_Expr_hasFVar(v___y_1626_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; 
v___x_1661_ = l_Lean_Expr_hasMVar(v___y_1626_);
if (v___x_1661_ == 0)
{
struct lean_results_1 _res = {v___y_1626_, v___y_1627_};
return _res;
}
else
{
goto v___jp_1628_;
}
}
else
{
goto v___jp_1628_;
}
}
else
{
goto v___jp_1628_;
}
v___jp_1628_:
{
lean_object* v___x_1629_; lean_object* v_visitedExpr_1630_; lean_object* v___x_1631_; 
v___x_1629_ = lean_st_ref_get(v_a_1620_);
v_visitedExpr_1630_ = lean_ctor_get(v___x_1629_, 1);
lean_inc_ref(v_visitedExpr_1630_);
lean_dec(v___x_1629_);
v___x_1631_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_visitedExpr_1630_, v___y_1626_);
lean_dec_ref(v_visitedExpr_1630_);
if (!lean_is_scalar(v___x_1631_))
{
lean_object* v_val_1657_; uint8_t v_tag_1658_; 
lean_dec(v___y_1626_);
v_val_1657_ = lean_ctor_get(v___x_1631_, 0);
lean_inc(v_val_1657_);
lean_dec_ref_known(v___x_1631_, 1);
v_tag_1658_ = 0;
struct lean_results_1 _res = {v_val_1657_, v_tag_1658_};
return _res;
}
else
{
lean_object* v___y_1632_; uint8_t v___y_1633_; 
lean_inc(v___y_1626_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExprAux(v___y_1626_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_);
v___y_1632_ = _res.v0;
v___y_1633_ = _res.v1;
}
if (v___y_1633_ == 0)
{
lean_object* v___x_1634_; lean_object* v_visitedLevel_1635_; lean_object* v_visitedExpr_1636_; lean_object* v_levelParams_1637_; lean_object* v_nextLevelIdx_1638_; lean_object* v_levelArgs_1639_; lean_object* v_newLocalDecls_1640_; lean_object* v_newLocalDeclsForMVars_1641_; lean_object* v_newLetDecls_1642_; lean_object* v_nextExprIdx_1643_; lean_object* v_exprMVarArgs_1644_; lean_object* v_exprFVarArgs_1645_; lean_object* v_toProcess_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1656_; 
v___x_1634_ = lean_st_ref_take(v_a_1620_);
v_visitedLevel_1635_ = lean_ctor_get(v___x_1634_, 0);
v_visitedExpr_1636_ = lean_ctor_get(v___x_1634_, 1);
v_levelParams_1637_ = lean_ctor_get(v___x_1634_, 2);
v_nextLevelIdx_1638_ = lean_ctor_get(v___x_1634_, 3);
v_levelArgs_1639_ = lean_ctor_get(v___x_1634_, 4);
v_newLocalDecls_1640_ = lean_ctor_get(v___x_1634_, 5);
v_newLocalDeclsForMVars_1641_ = lean_ctor_get(v___x_1634_, 6);
v_newLetDecls_1642_ = lean_ctor_get(v___x_1634_, 7);
v_nextExprIdx_1643_ = lean_ctor_get(v___x_1634_, 8);
v_exprMVarArgs_1644_ = lean_ctor_get(v___x_1634_, 9);
v_exprFVarArgs_1645_ = lean_ctor_get(v___x_1634_, 10);
v_toProcess_1646_ = lean_ctor_get(v___x_1634_, 11);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1634_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1648_ = v___x_1634_;
v_isShared_1649_ = v_isSharedCheck_1656_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_toProcess_1646_);
lean_inc(v_exprFVarArgs_1645_);
lean_inc(v_exprMVarArgs_1644_);
lean_inc(v_nextExprIdx_1643_);
lean_inc(v_newLetDecls_1642_);
lean_inc(v_newLocalDeclsForMVars_1641_);
lean_inc(v_newLocalDecls_1640_);
lean_inc(v_levelArgs_1639_);
lean_inc(v_nextLevelIdx_1638_);
lean_inc(v_levelParams_1637_);
lean_inc(v_visitedExpr_1636_);
lean_inc(v_visitedLevel_1635_);
lean_dec(v___x_1634_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1656_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___x_1650_; lean_object* v___x_1652_; 
lean_inc(v___y_1632_);
v___x_1650_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(v_visitedExpr_1636_, v___y_1626_, v___y_1632_);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 1, v___x_1650_);
v___x_1652_ = v___x_1648_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_visitedLevel_1635_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1655_, 2, v_levelParams_1637_);
lean_ctor_set(v_reuseFailAlloc_1655_, 3, v_nextLevelIdx_1638_);
lean_ctor_set(v_reuseFailAlloc_1655_, 4, v_levelArgs_1639_);
lean_ctor_set(v_reuseFailAlloc_1655_, 5, v_newLocalDecls_1640_);
lean_ctor_set(v_reuseFailAlloc_1655_, 6, v_newLocalDeclsForMVars_1641_);
lean_ctor_set(v_reuseFailAlloc_1655_, 7, v_newLetDecls_1642_);
lean_ctor_set(v_reuseFailAlloc_1655_, 8, v_nextExprIdx_1643_);
lean_ctor_set(v_reuseFailAlloc_1655_, 9, v_exprMVarArgs_1644_);
lean_ctor_set(v_reuseFailAlloc_1655_, 10, v_exprFVarArgs_1645_);
lean_ctor_set(v_reuseFailAlloc_1655_, 11, v_toProcess_1646_);
v___x_1652_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1653_; uint8_t v_tag_1654_; 
v___x_1653_ = lean_st_ref_put(v_a_1620_, v___x_1652_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___y_1632_, v_tag_1654_};
return _res;
}
}
}
else
{
lean_dec(v___y_1626_);
struct lean_results_1 _res = {v___y_1632_, v___y_1633_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_1626_, v___y_1627_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExpr___boxed(lean_object* v_e_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_){
_start:
{
lean_object* v_res_1670_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExpr(v_e_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_, v_a_1667_, v_a_1668_);
v_res_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1670_, 0, _res.v0);
}
lean_dec(v_a_1668_);
lean_dec_ref(v_a_1667_);
lean_dec(v_a_1666_);
lean_dec_ref(v_a_1665_);
lean_dec(v_a_1664_);
lean_dec_ref(v_a_1663_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux(lean_object* v_lctx_1671_, lean_object* v_i_1672_, lean_object* v_toProcess_1673_, lean_object* v_elem_1674_){
_start:
{
lean_object* v___x_1675_; uint8_t v___x_1676_; 
v___x_1675_ = lean_array_get_size(v_toProcess_1673_);
v___x_1676_ = lean_nat_dec_lt(v_i_1672_, v___x_1675_);
if (v___x_1676_ == 0)
{
lean_object* v___x_1677_; 
lean_dec(v_i_1672_);
v___x_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1677_, 0, v_elem_1674_);
lean_ctor_set(v___x_1677_, 1, v_toProcess_1673_);
return v___x_1677_;
}
else
{
lean_object* v_fvarId_1678_; lean_object* v_elem_x27_1679_; lean_object* v_fvarId_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; 
v_fvarId_1678_ = lean_ctor_get(v_elem_1674_, 0);
v_elem_x27_1679_ = lean_array_fget_borrowed(v_toProcess_1673_, v_i_1672_);
v_fvarId_1680_ = lean_ctor_get(v_elem_x27_1679_, 0);
v___x_1681_ = l_Lean_LocalContext_get_x21(v_lctx_1671_, v_fvarId_1678_);
v___x_1682_ = l_Lean_LocalDecl_index(v___x_1681_);
lean_dec_ref(v___x_1681_);
v___x_1683_ = l_Lean_LocalContext_get_x21(v_lctx_1671_, v_fvarId_1680_);
v___x_1684_ = l_Lean_LocalDecl_index(v___x_1683_);
lean_dec_ref(v___x_1683_);
v___x_1685_ = lean_nat_dec_lt(v___x_1682_, v___x_1684_);
lean_dec(v___x_1684_);
lean_dec(v___x_1682_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = lean_unsigned_to_nat(1u);
v___x_1687_ = lean_nat_add(v_i_1672_, v___x_1686_);
lean_dec(v_i_1672_);
v_i_1672_ = v___x_1687_;
goto _start;
}
else
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
lean_inc(v_elem_x27_1679_);
v___x_1689_ = lean_unsigned_to_nat(1u);
v___x_1690_ = lean_nat_add(v_i_1672_, v___x_1689_);
v___x_1691_ = lean_array_fset(v_toProcess_1673_, v_i_1672_, v_elem_1674_);
lean_dec(v_i_1672_);
v_i_1672_ = v___x_1690_;
v_toProcess_1673_ = v___x_1691_;
v_elem_1674_ = v_elem_x27_1679_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux___boxed(lean_object* v_lctx_1693_, lean_object* v_i_1694_, lean_object* v_toProcess_1695_, lean_object* v_elem_1696_){
_start:
{
lean_object* v_res_1697_; 
v_res_1697_ = l_Lean_Meta_Closure_pickNextToProcessAux(v_lctx_1693_, v_i_1694_, v_toProcess_1695_, v_elem_1696_);
lean_dec_ref(v_lctx_1693_);
return v_res_1697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(lean_object* v_a_1698_, lean_object* v_a_1699_){
_start:
{
lean_object* v_lctx_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v_toProcess_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v_lctx_1701_ = lean_ctor_get(v_a_1699_, 2);
v___x_1702_ = ((lean_object*)(l_Lean_Meta_Closure_instInhabitedToProcessElement_default));
v___x_1703_ = lean_st_ref_get(v_a_1698_);
v_toProcess_1704_ = lean_ctor_get(v___x_1703_, 11);
lean_inc_ref(v_toProcess_1704_);
lean_dec(v___x_1703_);
v___x_1705_ = lean_array_get_size(v_toProcess_1704_);
lean_dec_ref(v_toProcess_1704_);
v___x_1706_ = lean_unsigned_to_nat(0u);
v___x_1707_ = lean_nat_dec_eq(v___x_1705_, v___x_1706_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; lean_object* v_visitedLevel_1709_; lean_object* v_visitedExpr_1710_; lean_object* v_levelParams_1711_; lean_object* v_nextLevelIdx_1712_; lean_object* v_levelArgs_1713_; lean_object* v_newLocalDecls_1714_; lean_object* v_newLocalDeclsForMVars_1715_; lean_object* v_newLetDecls_1716_; lean_object* v_nextExprIdx_1717_; lean_object* v_exprMVarArgs_1718_; lean_object* v_exprFVarArgs_1719_; lean_object* v_toProcess_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1738_; 
v___x_1708_ = lean_st_ref_take(v_a_1698_);
v_visitedLevel_1709_ = lean_ctor_get(v___x_1708_, 0);
v_visitedExpr_1710_ = lean_ctor_get(v___x_1708_, 1);
v_levelParams_1711_ = lean_ctor_get(v___x_1708_, 2);
v_nextLevelIdx_1712_ = lean_ctor_get(v___x_1708_, 3);
v_levelArgs_1713_ = lean_ctor_get(v___x_1708_, 4);
v_newLocalDecls_1714_ = lean_ctor_get(v___x_1708_, 5);
v_newLocalDeclsForMVars_1715_ = lean_ctor_get(v___x_1708_, 6);
v_newLetDecls_1716_ = lean_ctor_get(v___x_1708_, 7);
v_nextExprIdx_1717_ = lean_ctor_get(v___x_1708_, 8);
v_exprMVarArgs_1718_ = lean_ctor_get(v___x_1708_, 9);
v_exprFVarArgs_1719_ = lean_ctor_get(v___x_1708_, 10);
v_toProcess_1720_ = lean_ctor_get(v___x_1708_, 11);
v_isSharedCheck_1738_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1722_ = v___x_1708_;
v_isShared_1723_ = v_isSharedCheck_1738_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_toProcess_1720_);
lean_inc(v_exprFVarArgs_1719_);
lean_inc(v_exprMVarArgs_1718_);
lean_inc(v_nextExprIdx_1717_);
lean_inc(v_newLetDecls_1716_);
lean_inc(v_newLocalDeclsForMVars_1715_);
lean_inc(v_newLocalDecls_1714_);
lean_inc(v_levelArgs_1713_);
lean_inc(v_nextLevelIdx_1712_);
lean_inc(v_levelParams_1711_);
lean_inc(v_visitedExpr_1710_);
lean_inc(v_visitedLevel_1709_);
lean_dec(v___x_1708_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1738_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v_fst_1730_; lean_object* v_snd_1731_; lean_object* v___x_1732_; lean_object* v___x_1734_; 
v___x_1724_ = lean_array_get_size(v_toProcess_1720_);
v___x_1725_ = lean_unsigned_to_nat(1u);
v___x_1726_ = lean_nat_sub(v___x_1724_, v___x_1725_);
v___x_1727_ = lean_array_get(v___x_1702_, v_toProcess_1720_, v___x_1726_);
lean_dec(v___x_1726_);
v___x_1728_ = lean_array_pop(v_toProcess_1720_);
v___x_1729_ = l_Lean_Meta_Closure_pickNextToProcessAux(v_lctx_1701_, v___x_1706_, v___x_1728_, v___x_1727_);
v_fst_1730_ = lean_ctor_get(v___x_1729_, 0);
lean_inc(v_fst_1730_);
v_snd_1731_ = lean_ctor_get(v___x_1729_, 1);
lean_inc(v_snd_1731_);
lean_dec_ref(v___x_1729_);
v___x_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1732_, 0, v_fst_1730_);
if (v_isShared_1723_ == 0)
{
lean_ctor_set(v___x_1722_, 11, v_snd_1731_);
v___x_1734_ = v___x_1722_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v_visitedLevel_1709_);
lean_ctor_set(v_reuseFailAlloc_1737_, 1, v_visitedExpr_1710_);
lean_ctor_set(v_reuseFailAlloc_1737_, 2, v_levelParams_1711_);
lean_ctor_set(v_reuseFailAlloc_1737_, 3, v_nextLevelIdx_1712_);
lean_ctor_set(v_reuseFailAlloc_1737_, 4, v_levelArgs_1713_);
lean_ctor_set(v_reuseFailAlloc_1737_, 5, v_newLocalDecls_1714_);
lean_ctor_set(v_reuseFailAlloc_1737_, 6, v_newLocalDeclsForMVars_1715_);
lean_ctor_set(v_reuseFailAlloc_1737_, 7, v_newLetDecls_1716_);
lean_ctor_set(v_reuseFailAlloc_1737_, 8, v_nextExprIdx_1717_);
lean_ctor_set(v_reuseFailAlloc_1737_, 9, v_exprMVarArgs_1718_);
lean_ctor_set(v_reuseFailAlloc_1737_, 10, v_exprFVarArgs_1719_);
lean_ctor_set(v_reuseFailAlloc_1737_, 11, v_snd_1731_);
v___x_1734_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
lean_object* v___x_1735_; uint8_t v_tag_1736_; 
v___x_1735_ = lean_st_ref_put(v_a_1698_, v___x_1734_);
v_tag_1736_ = 0;
struct lean_results_1 _res = {v___x_1732_, v_tag_1736_};
return _res;
}
}
}
else
{
lean_object* v___x_1739_; uint8_t v_tag_1740_; 
v___x_1739_ = lean_box(0);
v_tag_1740_ = 0;
struct lean_results_1 _res = {v___x_1739_, v_tag_1740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg___boxed(lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(v_a_1741_, v_a_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
lean_dec_ref(v_a_1742_);
lean_dec(v_a_1741_);
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pickNextToProcess_x3f(lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
return l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(v_a_1746_, v_a_1747_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___boxed(lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_){
_start:
{
lean_object* v_res_1761_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pickNextToProcess_x3f(v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_);
v_res_1761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1761_, 0, _res.v0);
}
lean_dec(v_a_1759_);
lean_dec_ref(v_a_1758_);
lean_dec(v_a_1757_);
lean_dec_ref(v_a_1756_);
lean_dec(v_a_1755_);
lean_dec_ref(v_a_1754_);
return v_res_1761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushFVarArg___redArg(lean_object* v_e_1762_, lean_object* v_a_1763_){
_start:
{
lean_object* v___x_1765_; lean_object* v_visitedLevel_1766_; lean_object* v_visitedExpr_1767_; lean_object* v_levelParams_1768_; lean_object* v_nextLevelIdx_1769_; lean_object* v_levelArgs_1770_; lean_object* v_newLocalDecls_1771_; lean_object* v_newLocalDeclsForMVars_1772_; lean_object* v_newLetDecls_1773_; lean_object* v_nextExprIdx_1774_; lean_object* v_exprMVarArgs_1775_; lean_object* v_exprFVarArgs_1776_; lean_object* v_toProcess_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1788_; 
v___x_1765_ = lean_st_ref_take(v_a_1763_);
v_visitedLevel_1766_ = lean_ctor_get(v___x_1765_, 0);
v_visitedExpr_1767_ = lean_ctor_get(v___x_1765_, 1);
v_levelParams_1768_ = lean_ctor_get(v___x_1765_, 2);
v_nextLevelIdx_1769_ = lean_ctor_get(v___x_1765_, 3);
v_levelArgs_1770_ = lean_ctor_get(v___x_1765_, 4);
v_newLocalDecls_1771_ = lean_ctor_get(v___x_1765_, 5);
v_newLocalDeclsForMVars_1772_ = lean_ctor_get(v___x_1765_, 6);
v_newLetDecls_1773_ = lean_ctor_get(v___x_1765_, 7);
v_nextExprIdx_1774_ = lean_ctor_get(v___x_1765_, 8);
v_exprMVarArgs_1775_ = lean_ctor_get(v___x_1765_, 9);
v_exprFVarArgs_1776_ = lean_ctor_get(v___x_1765_, 10);
v_toProcess_1777_ = lean_ctor_get(v___x_1765_, 11);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1765_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1779_ = v___x_1765_;
v_isShared_1780_ = v_isSharedCheck_1788_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_toProcess_1777_);
lean_inc(v_exprFVarArgs_1776_);
lean_inc(v_exprMVarArgs_1775_);
lean_inc(v_nextExprIdx_1774_);
lean_inc(v_newLetDecls_1773_);
lean_inc(v_newLocalDeclsForMVars_1772_);
lean_inc(v_newLocalDecls_1771_);
lean_inc(v_levelArgs_1770_);
lean_inc(v_nextLevelIdx_1769_);
lean_inc(v_levelParams_1768_);
lean_inc(v_visitedExpr_1767_);
lean_inc(v_visitedLevel_1766_);
lean_dec(v___x_1765_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1788_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1784_; 
v___x_1781_ = lean_box(0);
v___x_1782_ = lean_array_push(v_exprFVarArgs_1776_, v_e_1762_);
if (v_isShared_1780_ == 0)
{
lean_ctor_set(v___x_1779_, 10, v___x_1782_);
v___x_1784_ = v___x_1779_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_visitedLevel_1766_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v_visitedExpr_1767_);
lean_ctor_set(v_reuseFailAlloc_1787_, 2, v_levelParams_1768_);
lean_ctor_set(v_reuseFailAlloc_1787_, 3, v_nextLevelIdx_1769_);
lean_ctor_set(v_reuseFailAlloc_1787_, 4, v_levelArgs_1770_);
lean_ctor_set(v_reuseFailAlloc_1787_, 5, v_newLocalDecls_1771_);
lean_ctor_set(v_reuseFailAlloc_1787_, 6, v_newLocalDeclsForMVars_1772_);
lean_ctor_set(v_reuseFailAlloc_1787_, 7, v_newLetDecls_1773_);
lean_ctor_set(v_reuseFailAlloc_1787_, 8, v_nextExprIdx_1774_);
lean_ctor_set(v_reuseFailAlloc_1787_, 9, v_exprMVarArgs_1775_);
lean_ctor_set(v_reuseFailAlloc_1787_, 10, v___x_1782_);
lean_ctor_set(v_reuseFailAlloc_1787_, 11, v_toProcess_1777_);
v___x_1784_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
lean_object* v___x_1785_; uint8_t v_tag_1786_; 
v___x_1785_ = lean_st_ref_put(v_a_1763_, v___x_1784_);
v_tag_1786_ = 0;
struct lean_results_1 _res = {v___x_1781_, v_tag_1786_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___redArg___boxed(lean_object* v_e_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v_res_1792_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushFVarArg___redArg(v_e_1789_, v_a_1790_);
v_res_1792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1792_, 0, _res.v0);
}
lean_dec(v_a_1790_);
return v_res_1792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushFVarArg(lean_object* v_e_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_){
_start:
{
return l_Lean_Meta_Closure_pushFVarArg___redArg(v_e_1793_, v_a_1795_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___boxed(lean_object* v_e_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_){
_start:
{
lean_object* v_res_1811_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushFVarArg(v_e_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_);
v_res_1811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1811_, 0, _res.v0);
}
lean_dec(v_a_1809_);
lean_dec_ref(v_a_1808_);
lean_dec(v_a_1807_);
lean_dec_ref(v_a_1806_);
lean_dec(v_a_1805_);
lean_dec_ref(v_a_1804_);
return v_res_1811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_pushLocalDecl(lean_object* v_newFVarId_1812_, lean_object* v_userName_1813_, lean_object* v_type_1814_, uint8_t v_bi_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_){
_start:
{
lean_object* v___y_1823_; uint8_t v___y_1824_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExpr(v_type_1814_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_);
v___y_1823_ = _res.v0;
v___y_1824_ = _res.v1;
}
if (v___y_1824_ == 0)
{
lean_object* v___x_1825_; lean_object* v_visitedLevel_1826_; lean_object* v_visitedExpr_1827_; lean_object* v_levelParams_1828_; lean_object* v_nextLevelIdx_1829_; lean_object* v_levelArgs_1830_; lean_object* v_newLocalDecls_1831_; lean_object* v_newLocalDeclsForMVars_1832_; lean_object* v_newLetDecls_1833_; lean_object* v_nextExprIdx_1834_; lean_object* v_exprMVarArgs_1835_; lean_object* v_exprFVarArgs_1836_; lean_object* v_toProcess_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1851_; 
v___x_1825_ = lean_st_ref_take(v_a_1817_);
v_visitedLevel_1826_ = lean_ctor_get(v___x_1825_, 0);
v_visitedExpr_1827_ = lean_ctor_get(v___x_1825_, 1);
v_levelParams_1828_ = lean_ctor_get(v___x_1825_, 2);
v_nextLevelIdx_1829_ = lean_ctor_get(v___x_1825_, 3);
v_levelArgs_1830_ = lean_ctor_get(v___x_1825_, 4);
v_newLocalDecls_1831_ = lean_ctor_get(v___x_1825_, 5);
v_newLocalDeclsForMVars_1832_ = lean_ctor_get(v___x_1825_, 6);
v_newLetDecls_1833_ = lean_ctor_get(v___x_1825_, 7);
v_nextExprIdx_1834_ = lean_ctor_get(v___x_1825_, 8);
v_exprMVarArgs_1835_ = lean_ctor_get(v___x_1825_, 9);
v_exprFVarArgs_1836_ = lean_ctor_get(v___x_1825_, 10);
v_toProcess_1837_ = lean_ctor_get(v___x_1825_, 11);
v_isSharedCheck_1851_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1839_ = v___x_1825_;
v_isShared_1840_ = v_isSharedCheck_1851_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_toProcess_1837_);
lean_inc(v_exprFVarArgs_1836_);
lean_inc(v_exprMVarArgs_1835_);
lean_inc(v_nextExprIdx_1834_);
lean_inc(v_newLetDecls_1833_);
lean_inc(v_newLocalDeclsForMVars_1832_);
lean_inc(v_newLocalDecls_1831_);
lean_inc(v_levelArgs_1830_);
lean_inc(v_nextLevelIdx_1829_);
lean_inc(v_levelParams_1828_);
lean_inc(v_visitedExpr_1827_);
lean_inc(v_visitedLevel_1826_);
lean_dec(v___x_1825_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1851_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1841_; lean_object* v___x_1842_; uint8_t v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1847_; 
v___x_1841_ = lean_box(0);
v___x_1842_ = lean_unsigned_to_nat(0u);
v___x_1843_ = 0;
v___x_1844_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v_newFVarId_1812_);
lean_ctor_set(v___x_1844_, 2, v_userName_1813_);
lean_ctor_set(v___x_1844_, 3, v___y_1823_);
lean_ctor_set_uint8(v___x_1844_, sizeof(void*)*4, v_bi_1815_);
lean_ctor_set_uint8(v___x_1844_, sizeof(void*)*4 + 1, v___x_1843_);
v___x_1845_ = lean_array_push(v_newLocalDecls_1831_, v___x_1844_);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 5, v___x_1845_);
v___x_1847_ = v___x_1839_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_visitedLevel_1826_);
lean_ctor_set(v_reuseFailAlloc_1850_, 1, v_visitedExpr_1827_);
lean_ctor_set(v_reuseFailAlloc_1850_, 2, v_levelParams_1828_);
lean_ctor_set(v_reuseFailAlloc_1850_, 3, v_nextLevelIdx_1829_);
lean_ctor_set(v_reuseFailAlloc_1850_, 4, v_levelArgs_1830_);
lean_ctor_set(v_reuseFailAlloc_1850_, 5, v___x_1845_);
lean_ctor_set(v_reuseFailAlloc_1850_, 6, v_newLocalDeclsForMVars_1832_);
lean_ctor_set(v_reuseFailAlloc_1850_, 7, v_newLetDecls_1833_);
lean_ctor_set(v_reuseFailAlloc_1850_, 8, v_nextExprIdx_1834_);
lean_ctor_set(v_reuseFailAlloc_1850_, 9, v_exprMVarArgs_1835_);
lean_ctor_set(v_reuseFailAlloc_1850_, 10, v_exprFVarArgs_1836_);
lean_ctor_set(v_reuseFailAlloc_1850_, 11, v_toProcess_1837_);
v___x_1847_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
lean_object* v___x_1848_; uint8_t v_tag_1849_; 
v___x_1848_ = lean_st_ref_put(v_a_1817_, v___x_1847_);
v_tag_1849_ = 0;
struct lean_results_1 _res = {v___x_1841_, v_tag_1849_};
return _res;
}
}
}
else
{
uint8_t v_tag_1852_; 
lean_dec(v_userName_1813_);
lean_dec(v_newFVarId_1812_);
v_tag_1852_ = 1;
struct lean_results_1 _res = {v___y_1823_, v_tag_1852_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushLocalDecl___boxed(lean_object* v_newFVarId_1853_, lean_object* v_userName_1854_, lean_object* v_type_1855_, lean_object* v_bi_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
uint8_t v_bi_boxed_1864_; lean_object* v_res_1865_; 
v_bi_boxed_1864_ = lean_unbox(v_bi_1856_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushLocalDecl(v_newFVarId_1853_, v_userName_1854_, v_type_1855_, v_bi_boxed_1864_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
v_res_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1865_, 0, _res.v0);
}
lean_dec(v_a_1862_);
lean_dec_ref(v_a_1861_);
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_a_1857_);
return v_res_1865_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(lean_object* v_k_1866_, lean_object* v_t_1867_){
_start:
{
if (!lean_is_scalar(v_t_1867_))
{
lean_object* v_k_1868_; lean_object* v_l_1869_; lean_object* v_r_1870_; uint8_t v___x_1871_; 
v_k_1868_ = lean_ctor_get(v_t_1867_, 1);
v_l_1869_ = lean_ctor_get(v_t_1867_, 3);
v_r_1870_ = lean_ctor_get(v_t_1867_, 4);
v___x_1871_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1866_, v_k_1868_);
switch(v___x_1871_)
{
case 0:
{
v_t_1867_ = v_l_1869_;
goto _start;
}
case 1:
{
uint8_t v___x_1873_; 
v___x_1873_ = 1;
return v___x_1873_;
}
case 2:
{
v_t_1867_ = v_r_1870_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1875_; 
v___x_1875_ = 0;
return v___x_1875_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg___boxed(lean_object* v_k_1876_, lean_object* v_t_1877_){
_start:
{
uint8_t v_res_1878_; lean_object* v_r_1879_; 
v_res_1878_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(v_k_1876_, v_t_1877_);
lean_dec(v_t_1877_);
lean_dec(v_k_1876_);
v_r_1879_ = lean_box(v_res_1878_);
return v_r_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(lean_object* v_newFVarId_1880_, lean_object* v_a_1881_, size_t v_sz_1882_, size_t v_i_1883_, lean_object* v_bs_1884_){
_start:
{
uint8_t v___x_1885_; 
v___x_1885_ = lean_usize_dec_lt(v_i_1883_, v_sz_1882_);
if (v___x_1885_ == 0)
{
lean_dec(v_newFVarId_1880_);
return v_bs_1884_;
}
else
{
lean_object* v_v_1886_; lean_object* v___x_1887_; lean_object* v_bs_x27_1888_; lean_object* v___x_1889_; size_t v___x_1890_; size_t v___x_1891_; lean_object* v___x_1892_; 
v_v_1886_ = lean_array_uget(v_bs_1884_, v_i_1883_);
v___x_1887_ = lean_unsigned_to_nat(0u);
v_bs_x27_1888_ = lean_array_uset(v_bs_1884_, v_i_1883_, v___x_1887_);
lean_inc(v_newFVarId_1880_);
v___x_1889_ = l_Lean_LocalDecl_replaceFVarId(v_newFVarId_1880_, v_a_1881_, v_v_1886_);
v___x_1890_ = ((size_t)1ULL);
v___x_1891_ = lean_usize_add(v_i_1883_, v___x_1890_);
v___x_1892_ = lean_array_uset(v_bs_x27_1888_, v_i_1883_, v___x_1889_);
v_i_1883_ = v___x_1891_;
v_bs_1884_ = v___x_1892_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1___boxed(lean_object* v_newFVarId_1894_, lean_object* v_a_1895_, lean_object* v_sz_1896_, lean_object* v_i_1897_, lean_object* v_bs_1898_){
_start:
{
size_t v_sz_boxed_1899_; size_t v_i_boxed_1900_; lean_object* v_res_1901_; 
v_sz_boxed_1899_ = lean_unbox_usize(v_sz_1896_);
lean_dec(v_sz_1896_);
v_i_boxed_1900_ = lean_unbox_usize(v_i_1897_);
lean_dec(v_i_1897_);
v_res_1901_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(v_newFVarId_1894_, v_a_1895_, v_sz_boxed_1899_, v_i_boxed_1900_, v_bs_1898_);
lean_dec_ref(v_a_1895_);
return v_res_1901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_process(lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_){
_start:
{
lean_object* v___y_1909_; uint8_t v___y_1910_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(v_a_1903_, v_a_1904_);
v___y_1909_ = _res.v0;
v___y_1910_ = _res.v1;
}
if (v___y_1910_ == 0)
{
if (!lean_is_scalar(v___y_1909_))
{
lean_object* v_val_1913_; lean_object* v_fvarId_1914_; lean_object* v_newFVarId_1915_; lean_object* v___y_1916_; uint8_t v___y_1917_; 
v_val_1913_ = lean_ctor_get(v___y_1909_, 0);
lean_inc(v_val_1913_);
lean_dec_ref_known(v___y_1909_, 1);
v_fvarId_1914_ = lean_ctor_get(v_val_1913_, 0);
lean_inc_n(v_fvarId_1914_, 2);
v_newFVarId_1915_ = lean_ctor_get(v_val_1913_, 1);
lean_inc(v_newFVarId_1915_);
lean_dec(v_val_1913_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_1914_, v_a_1904_, v_a_1906_, v_a_1907_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
if (lean_obj_tag(v___y_1916_) == 0)
{
lean_object* v_userName_1918_; lean_object* v_type_1919_; uint8_t v_bi_1920_; lean_object* v___y_1921_; uint8_t v___y_1922_; 
v_userName_1918_ = lean_ctor_get(v___y_1916_, 2);
lean_inc(v_userName_1918_);
v_type_1919_ = lean_ctor_get(v___y_1916_, 3);
lean_inc_ref(v_type_1919_);
v_bi_1920_ = lean_ctor_get_uint8(v___y_1916_, sizeof(void*)*4);
lean_dec_ref_known(v___y_1916_, 4);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushLocalDecl(v_newFVarId_1915_, v_userName_1918_, v_type_1919_, v_bi_1920_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
if (v___y_1922_ == 0)
{
lean_object* v___x_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; 
lean_dec(v___y_1921_);
v___x_1923_ = l_Lean_mkFVar(v_fvarId_1914_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushFVarArg___redArg(v___x_1923_, v_a_1903_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
if (v___y_1925_ == 0)
{
lean_dec(v___y_1924_);
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1924_, v___y_1925_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1914_);
struct lean_results_1 _res = {v___y_1921_, v___y_1922_};
return _res;
}
}
else
{
lean_object* v_userName_1928_; lean_object* v_type_1929_; lean_object* v_value_1930_; uint8_t v_nondep_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_2007_; 
v_userName_1928_ = lean_ctor_get(v___y_1916_, 2);
v_type_1929_ = lean_ctor_get(v___y_1916_, 3);
v_value_1930_ = lean_ctor_get(v___y_1916_, 4);
v_nondep_1931_ = lean_ctor_get_uint8(v___y_1916_, sizeof(void*)*5);
v_isSharedCheck_2007_ = !lean_is_exclusive(v___y_1916_);
if (v_isSharedCheck_2007_ == 0)
{
lean_object* v_unused_2008_; lean_object* v_unused_2009_; 
v_unused_2008_ = lean_ctor_get(v___y_1916_, 1);
lean_dec(v_unused_2008_);
v_unused_2009_ = lean_ctor_get(v___y_1916_, 0);
lean_dec(v_unused_2009_);
v___x_1933_ = v___y_1916_;
v_isShared_1934_ = v_isSharedCheck_2007_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_value_1930_);
lean_inc(v_type_1929_);
lean_inc(v_userName_1928_);
lean_dec(v___y_1916_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_2007_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___y_1935_; uint8_t v___y_1936_; 
{
struct lean_results_1 _res = l_Lean_Meta_getZetaDeltaFVarIds___redArg(v_a_1905_);
v___y_1935_ = _res.v0;
v___y_1936_ = _res.v1;
}
if (v___y_1936_ == 0)
{
if (v_nondep_1931_ == 0)
{
uint8_t v___x_1946_; 
v___x_1946_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(v_fvarId_1914_, v___y_1935_);
lean_dec(v___y_1935_);
if (v___x_1946_ == 0)
{
lean_del_object(v___x_1933_);
lean_dec_ref(v_value_1930_);
goto v___jp_1937_;
}
else
{
lean_object* v___y_1947_; uint8_t v___y_1948_; 
lean_dec(v_fvarId_1914_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExpr(v_type_1929_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
if (v___y_1948_ == 0)
{
lean_object* v___y_1949_; uint8_t v___y_1950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExpr(v_value_1930_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
lean_object* v___x_1951_; lean_object* v_visitedLevel_1952_; lean_object* v_visitedExpr_1953_; lean_object* v_levelParams_1954_; lean_object* v_nextLevelIdx_1955_; lean_object* v_levelArgs_1956_; lean_object* v_newLocalDecls_1957_; lean_object* v_newLocalDeclsForMVars_1958_; lean_object* v_newLetDecls_1959_; lean_object* v_nextExprIdx_1960_; lean_object* v_exprMVarArgs_1961_; lean_object* v_exprFVarArgs_1962_; lean_object* v_toProcess_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_2003_; 
v___x_1951_ = lean_st_ref_take(v_a_1903_);
v_visitedLevel_1952_ = lean_ctor_get(v___x_1951_, 0);
v_visitedExpr_1953_ = lean_ctor_get(v___x_1951_, 1);
v_levelParams_1954_ = lean_ctor_get(v___x_1951_, 2);
v_nextLevelIdx_1955_ = lean_ctor_get(v___x_1951_, 3);
v_levelArgs_1956_ = lean_ctor_get(v___x_1951_, 4);
v_newLocalDecls_1957_ = lean_ctor_get(v___x_1951_, 5);
v_newLocalDeclsForMVars_1958_ = lean_ctor_get(v___x_1951_, 6);
v_newLetDecls_1959_ = lean_ctor_get(v___x_1951_, 7);
v_nextExprIdx_1960_ = lean_ctor_get(v___x_1951_, 8);
v_exprMVarArgs_1961_ = lean_ctor_get(v___x_1951_, 9);
v_exprFVarArgs_1962_ = lean_ctor_get(v___x_1951_, 10);
v_toProcess_1963_ = lean_ctor_get(v___x_1951_, 11);
v_isSharedCheck_2003_ = !lean_is_exclusive(v___x_1951_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1965_ = v___x_1951_;
v_isShared_1966_ = v_isSharedCheck_2003_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_toProcess_1963_);
lean_inc(v_exprFVarArgs_1962_);
lean_inc(v_exprMVarArgs_1961_);
lean_inc(v_nextExprIdx_1960_);
lean_inc(v_newLetDecls_1959_);
lean_inc(v_newLocalDeclsForMVars_1958_);
lean_inc(v_newLocalDecls_1957_);
lean_inc(v_levelArgs_1956_);
lean_inc(v_nextLevelIdx_1955_);
lean_inc(v_levelParams_1954_);
lean_inc(v_visitedExpr_1953_);
lean_inc(v_visitedLevel_1952_);
lean_dec(v___x_1951_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_2003_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v___x_1967_; uint8_t v___x_1968_; lean_object* v___x_1970_; 
v___x_1967_ = lean_unsigned_to_nat(0u);
v___x_1968_ = 0;
lean_inc(v___y_1949_);
lean_inc(v_newFVarId_1915_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 4, v___y_1949_);
lean_ctor_set(v___x_1933_, 3, v___y_1947_);
lean_ctor_set(v___x_1933_, 1, v_newFVarId_1915_);
lean_ctor_set(v___x_1933_, 0, v___x_1967_);
v___x_1970_ = v___x_1933_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v___x_1967_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v_newFVarId_1915_);
lean_ctor_set(v_reuseFailAlloc_2002_, 2, v_userName_1928_);
lean_ctor_set(v_reuseFailAlloc_2002_, 3, v___y_1947_);
lean_ctor_set(v_reuseFailAlloc_2002_, 4, v___y_1949_);
lean_ctor_set_uint8(v_reuseFailAlloc_2002_, sizeof(void*)*5, v_nondep_1931_);
v___x_1970_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
lean_object* v___x_1971_; lean_object* v___x_1973_; 
lean_ctor_set_uint8(v___x_1970_, sizeof(void*)*5 + 1, v___x_1968_);
v___x_1971_ = lean_array_push(v_newLetDecls_1959_, v___x_1970_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 7, v___x_1971_);
v___x_1973_ = v___x_1965_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v_visitedLevel_1952_);
lean_ctor_set(v_reuseFailAlloc_2001_, 1, v_visitedExpr_1953_);
lean_ctor_set(v_reuseFailAlloc_2001_, 2, v_levelParams_1954_);
lean_ctor_set(v_reuseFailAlloc_2001_, 3, v_nextLevelIdx_1955_);
lean_ctor_set(v_reuseFailAlloc_2001_, 4, v_levelArgs_1956_);
lean_ctor_set(v_reuseFailAlloc_2001_, 5, v_newLocalDecls_1957_);
lean_ctor_set(v_reuseFailAlloc_2001_, 6, v_newLocalDeclsForMVars_1958_);
lean_ctor_set(v_reuseFailAlloc_2001_, 7, v___x_1971_);
lean_ctor_set(v_reuseFailAlloc_2001_, 8, v_nextExprIdx_1960_);
lean_ctor_set(v_reuseFailAlloc_2001_, 9, v_exprMVarArgs_1961_);
lean_ctor_set(v_reuseFailAlloc_2001_, 10, v_exprFVarArgs_1962_);
lean_ctor_set(v_reuseFailAlloc_2001_, 11, v_toProcess_1963_);
v___x_1973_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v_visitedLevel_1976_; lean_object* v_visitedExpr_1977_; lean_object* v_levelParams_1978_; lean_object* v_nextLevelIdx_1979_; lean_object* v_levelArgs_1980_; lean_object* v_newLocalDecls_1981_; lean_object* v_newLocalDeclsForMVars_1982_; lean_object* v_newLetDecls_1983_; lean_object* v_nextExprIdx_1984_; lean_object* v_exprMVarArgs_1985_; lean_object* v_exprFVarArgs_1986_; lean_object* v_toProcess_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_2000_; 
v___x_1974_ = lean_st_ref_put(v_a_1903_, v___x_1973_);
v___x_1975_ = lean_st_ref_take(v_a_1903_);
v_visitedLevel_1976_ = lean_ctor_get(v___x_1975_, 0);
v_visitedExpr_1977_ = lean_ctor_get(v___x_1975_, 1);
v_levelParams_1978_ = lean_ctor_get(v___x_1975_, 2);
v_nextLevelIdx_1979_ = lean_ctor_get(v___x_1975_, 3);
v_levelArgs_1980_ = lean_ctor_get(v___x_1975_, 4);
v_newLocalDecls_1981_ = lean_ctor_get(v___x_1975_, 5);
v_newLocalDeclsForMVars_1982_ = lean_ctor_get(v___x_1975_, 6);
v_newLetDecls_1983_ = lean_ctor_get(v___x_1975_, 7);
v_nextExprIdx_1984_ = lean_ctor_get(v___x_1975_, 8);
v_exprMVarArgs_1985_ = lean_ctor_get(v___x_1975_, 9);
v_exprFVarArgs_1986_ = lean_ctor_get(v___x_1975_, 10);
v_toProcess_1987_ = lean_ctor_get(v___x_1975_, 11);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1989_ = v___x_1975_;
v_isShared_1990_ = v_isSharedCheck_2000_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_toProcess_1987_);
lean_inc(v_exprFVarArgs_1986_);
lean_inc(v_exprMVarArgs_1985_);
lean_inc(v_nextExprIdx_1984_);
lean_inc(v_newLetDecls_1983_);
lean_inc(v_newLocalDeclsForMVars_1982_);
lean_inc(v_newLocalDecls_1981_);
lean_inc(v_levelArgs_1980_);
lean_inc(v_nextLevelIdx_1979_);
lean_inc(v_levelParams_1978_);
lean_inc(v_visitedExpr_1977_);
lean_inc(v_visitedLevel_1976_);
lean_dec(v___x_1975_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_2000_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
size_t v_sz_1991_; size_t v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1995_; 
v_sz_1991_ = lean_array_size(v_newLocalDecls_1981_);
v___x_1992_ = ((size_t)0ULL);
v___x_1993_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(v_newFVarId_1915_, v___y_1949_, v_sz_1991_, v___x_1992_, v_newLocalDecls_1981_);
lean_dec(v___y_1949_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 5, v___x_1993_);
v___x_1995_ = v___x_1989_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_visitedLevel_1976_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_visitedExpr_1977_);
lean_ctor_set(v_reuseFailAlloc_1999_, 2, v_levelParams_1978_);
lean_ctor_set(v_reuseFailAlloc_1999_, 3, v_nextLevelIdx_1979_);
lean_ctor_set(v_reuseFailAlloc_1999_, 4, v_levelArgs_1980_);
lean_ctor_set(v_reuseFailAlloc_1999_, 5, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_1999_, 6, v_newLocalDeclsForMVars_1982_);
lean_ctor_set(v_reuseFailAlloc_1999_, 7, v_newLetDecls_1983_);
lean_ctor_set(v_reuseFailAlloc_1999_, 8, v_nextExprIdx_1984_);
lean_ctor_set(v_reuseFailAlloc_1999_, 9, v_exprMVarArgs_1985_);
lean_ctor_set(v_reuseFailAlloc_1999_, 10, v_exprFVarArgs_1986_);
lean_ctor_set(v_reuseFailAlloc_1999_, 11, v_toProcess_1987_);
v___x_1995_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1996_; 
v___x_1996_ = lean_st_ref_put(v_a_1903_, v___x_1995_);
goto _start;
}
}
}
}
}
}
else
{
uint8_t v_tag_2004_; 
lean_dec(v___y_1947_);
lean_del_object(v___x_1933_);
lean_dec(v_userName_1928_);
lean_dec(v_newFVarId_1915_);
v_tag_2004_ = 1;
struct lean_results_1 _res = {v___y_1949_, v_tag_2004_};
return _res;
}
}
else
{
uint8_t v_tag_2005_; 
lean_del_object(v___x_1933_);
lean_dec_ref(v_value_1930_);
lean_dec(v_userName_1928_);
lean_dec(v_newFVarId_1915_);
v_tag_2005_ = 1;
struct lean_results_1 _res = {v___y_1947_, v_tag_2005_};
return _res;
}
}
}
else
{
lean_dec(v___y_1935_);
lean_del_object(v___x_1933_);
lean_dec_ref(v_value_1930_);
goto v___jp_1937_;
}
v___jp_1937_:
{
uint8_t v___x_1938_; lean_object* v___y_1939_; uint8_t v___y_1940_; 
v___x_1938_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushLocalDecl(v_newFVarId_1915_, v_userName_1928_, v_type_1929_, v___x_1938_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
v___y_1939_ = _res.v0;
v___y_1940_ = _res.v1;
}
if (v___y_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
lean_dec(v___y_1939_);
v___x_1941_ = l_Lean_mkFVar(v_fvarId_1914_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_pushFVarArg___redArg(v___x_1941_, v_a_1903_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
if (v___y_1943_ == 0)
{
lean_dec(v___y_1942_);
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1942_, v___y_1943_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1914_);
struct lean_results_1 _res = {v___y_1939_, v___y_1940_};
return _res;
}
}
}
else
{
uint8_t v_tag_2006_; 
lean_del_object(v___x_1933_);
lean_dec_ref(v_value_1930_);
lean_dec_ref(v_type_1929_);
lean_dec(v_userName_1928_);
lean_dec(v_newFVarId_1915_);
lean_dec(v_fvarId_1914_);
v_tag_2006_ = 1;
struct lean_results_1 _res = {v___y_1935_, v_tag_2006_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2010_; 
lean_dec(v_newFVarId_1915_);
lean_dec(v_fvarId_1914_);
v_tag_2010_ = 1;
struct lean_results_1 _res = {v___y_1916_, v_tag_2010_};
return _res;
}
}
else
{
lean_object* v___x_1911_; uint8_t v_tag_1912_; 
v___x_1911_ = lean_box(0);
v_tag_1912_ = 0;
struct lean_results_1 _res = {v___x_1911_, v_tag_1912_};
return _res;
}
}
else
{
uint8_t v_tag_2011_; 
v_tag_2011_ = 1;
struct lean_results_1 _res = {v___y_1909_, v_tag_2011_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_process___boxed(lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_){
_start:
{
lean_object* v_res_2019_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_process(v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_);
v_res_2019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2019_, 0, _res.v0);
}
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
return v_res_2019_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0(lean_object* v_00_u03b2_2020_, lean_object* v_k_2021_, lean_object* v_t_2022_){
_start:
{
uint8_t v___x_2023_; 
v___x_2023_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(v_k_2021_, v_t_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___boxed(lean_object* v_00_u03b2_2024_, lean_object* v_k_2025_, lean_object* v_t_2026_){
_start:
{
uint8_t v_res_2027_; lean_object* v_r_2028_; 
v_res_2027_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0(v_00_u03b2_2024_, v_k_2025_, v_t_2026_);
lean_dec(v_t_2026_);
lean_dec(v_k_2025_);
v_r_2028_ = lean_box(v_res_2027_);
return v_r_2028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___lam__0(lean_object* v_decls_2029_, lean_object* v_xs_2030_, uint8_t v_isLambda_2031_, lean_object* v_i_2032_, lean_object* v_x_2033_, lean_object* v_b_2034_){
_start:
{
lean_object* v_decl_2035_; 
v_decl_2035_ = lean_array_fget_borrowed(v_decls_2029_, v_i_2032_);
if (lean_obj_tag(v_decl_2035_) == 0)
{
lean_object* v_userName_2036_; lean_object* v_type_2037_; uint8_t v_bi_2038_; lean_object* v_ty_2039_; 
v_userName_2036_ = lean_ctor_get(v_decl_2035_, 2);
v_type_2037_ = lean_ctor_get(v_decl_2035_, 3);
v_bi_2038_ = lean_ctor_get_uint8(v_decl_2035_, sizeof(void*)*4);
v_ty_2039_ = lean_expr_abstract_range(v_type_2037_, v_i_2032_, v_xs_2030_);
if (v_isLambda_2031_ == 0)
{
lean_object* v___x_2040_; 
lean_inc(v_userName_2036_);
v___x_2040_ = l_Lean_mkForall(v_userName_2036_, v_bi_2038_, v_ty_2039_, v_b_2034_);
return v___x_2040_;
}
else
{
lean_object* v___x_2041_; 
lean_inc(v_userName_2036_);
v___x_2041_ = l_Lean_mkLambda(v_userName_2036_, v_bi_2038_, v_ty_2039_, v_b_2034_);
return v___x_2041_;
}
}
else
{
lean_object* v_userName_2042_; lean_object* v_type_2043_; lean_object* v_value_2044_; uint8_t v_nondep_2045_; lean_object* v___x_2046_; uint8_t v___x_2047_; 
v_userName_2042_ = lean_ctor_get(v_decl_2035_, 2);
v_type_2043_ = lean_ctor_get(v_decl_2035_, 3);
v_value_2044_ = lean_ctor_get(v_decl_2035_, 4);
v_nondep_2045_ = lean_ctor_get_uint8(v_decl_2035_, sizeof(void*)*5);
v___x_2046_ = lean_unsigned_to_nat(0u);
v___x_2047_ = lean_expr_has_loose_bvar(v_b_2034_, v___x_2046_);
if (v___x_2047_ == 0)
{
lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2048_ = lean_unsigned_to_nat(1u);
v___x_2049_ = lean_expr_lower_loose_bvars(v_b_2034_, v___x_2048_, v___x_2048_);
lean_dec_ref(v_b_2034_);
return v___x_2049_;
}
else
{
lean_object* v_ty_2050_; lean_object* v_val_2051_; lean_object* v___x_2052_; 
v_ty_2050_ = lean_expr_abstract_range(v_type_2043_, v_i_2032_, v_xs_2030_);
v_val_2051_ = lean_expr_abstract_range(v_value_2044_, v_i_2032_, v_xs_2030_);
lean_inc(v_userName_2042_);
v___x_2052_ = l_Lean_Expr_letE___override(v_userName_2042_, v_ty_2050_, v_val_2051_, v_b_2034_, v_nondep_2045_);
return v___x_2052_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___lam__0___boxed(lean_object* v_decls_2053_, lean_object* v_xs_2054_, lean_object* v_isLambda_2055_, lean_object* v_i_2056_, lean_object* v_x_2057_, lean_object* v_b_2058_){
_start:
{
uint8_t v_isLambda_boxed_2059_; lean_object* v_res_2060_; 
v_isLambda_boxed_2059_ = lean_unbox(v_isLambda_2055_);
v_res_2060_ = l_Lean_Meta_Closure_mkBinding___lam__0(v_decls_2053_, v_xs_2054_, v_isLambda_boxed_2059_, v_i_2056_, v_x_2057_, v_b_2058_);
lean_dec(v_i_2056_);
lean_dec_ref(v_xs_2054_);
lean_dec_ref(v_decls_2053_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding(uint8_t v_isLambda_2081_, lean_object* v_decls_2082_, lean_object* v_b_2083_){
_start:
{
lean_object* v___f_2084_; lean_object* v___x_2085_; size_t v_sz_2086_; size_t v___x_2087_; lean_object* v_xs_2088_; lean_object* v___x_2089_; lean_object* v___f_2090_; lean_object* v_b_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
v___f_2084_ = ((lean_object*)(l_Lean_Meta_Closure_mkBinding___closed__0));
v___x_2085_ = ((lean_object*)(l_Lean_Meta_Closure_mkBinding___closed__10));
v_sz_2086_ = lean_array_size(v_decls_2082_);
v___x_2087_ = ((size_t)0ULL);
lean_inc_ref_n(v_decls_2082_, 2);
v_xs_2088_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2085_, v___f_2084_, v_sz_2086_, v___x_2087_, v_decls_2082_);
v___x_2089_ = lean_box(v_isLambda_2081_);
lean_inc(v_xs_2088_);
v___f_2090_ = lean_alloc_closure((void*)(l_Lean_Meta_Closure_mkBinding___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2090_, 0, v_decls_2082_);
lean_closure_set(v___f_2090_, 1, v_xs_2088_);
lean_closure_set(v___f_2090_, 2, v___x_2089_);
v_b_2091_ = lean_expr_abstract(v_b_2083_, v_xs_2088_);
lean_dec(v_xs_2088_);
v___x_2092_ = lean_array_get_size(v_decls_2082_);
lean_dec_ref(v_decls_2082_);
v___x_2093_ = l_Nat_foldRev___redArg(v___x_2092_, v___f_2090_, v_b_2091_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___boxed(lean_object* v_isLambda_2094_, lean_object* v_decls_2095_, lean_object* v_b_2096_){
_start:
{
uint8_t v_isLambda_boxed_2097_; lean_object* v_res_2098_; 
v_isLambda_boxed_2097_ = lean_unbox(v_isLambda_2094_);
v_res_2098_ = l_Lean_Meta_Closure_mkBinding(v_isLambda_boxed_2097_, v_decls_2095_, v_b_2096_);
lean_dec_ref(v_b_2096_);
return v_res_2098_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(size_t v_sz_2099_, size_t v_i_2100_, lean_object* v_bs_2101_){
_start:
{
uint8_t v___x_2102_; 
v___x_2102_ = lean_usize_dec_lt(v_i_2100_, v_sz_2099_);
if (v___x_2102_ == 0)
{
return v_bs_2101_;
}
else
{
lean_object* v_v_2103_; lean_object* v___x_2104_; lean_object* v_bs_x27_2105_; lean_object* v___x_2106_; size_t v___x_2107_; size_t v___x_2108_; lean_object* v___x_2109_; 
v_v_2103_ = lean_array_uget(v_bs_2101_, v_i_2100_);
v___x_2104_ = lean_unsigned_to_nat(0u);
v_bs_x27_2105_ = lean_array_uset(v_bs_2101_, v_i_2100_, v___x_2104_);
v___x_2106_ = l_Lean_LocalDecl_toExpr(v_v_2103_);
v___x_2107_ = ((size_t)1ULL);
v___x_2108_ = lean_usize_add(v_i_2100_, v___x_2107_);
v___x_2109_ = lean_array_uset(v_bs_x27_2105_, v_i_2100_, v___x_2106_);
v_i_2100_ = v___x_2108_;
v_bs_2101_ = v___x_2109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0___boxed(lean_object* v_sz_2111_, lean_object* v_i_2112_, lean_object* v_bs_2113_){
_start:
{
size_t v_sz_boxed_2114_; size_t v_i_boxed_2115_; lean_object* v_res_2116_; 
v_sz_boxed_2114_ = lean_unbox_usize(v_sz_2111_);
lean_dec(v_sz_2111_);
v_i_boxed_2115_ = lean_unbox_usize(v_i_2112_);
lean_dec(v_i_2112_);
v_res_2116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(v_sz_boxed_2114_, v_i_boxed_2115_, v_bs_2113_);
return v_res_2116_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(lean_object* v_decls_2117_, lean_object* v_xs_2118_, lean_object* v_x_2119_, lean_object* v_x_2120_){
_start:
{
lean_object* v_zero_2121_; uint8_t v_isZero_2122_; 
v_zero_2121_ = lean_unsigned_to_nat(0u);
v_isZero_2122_ = lean_nat_dec_eq(v_x_2119_, v_zero_2121_);
if (v_isZero_2122_ == 1)
{
lean_dec(v_x_2119_);
return v_x_2120_;
}
else
{
lean_object* v_one_2123_; lean_object* v_n_2124_; lean_object* v_decl_2125_; 
v_one_2123_ = lean_unsigned_to_nat(1u);
v_n_2124_ = lean_nat_sub(v_x_2119_, v_one_2123_);
lean_dec(v_x_2119_);
v_decl_2125_ = lean_array_fget_borrowed(v_decls_2117_, v_n_2124_);
if (lean_obj_tag(v_decl_2125_) == 0)
{
lean_object* v_userName_2126_; lean_object* v_type_2127_; uint8_t v_bi_2128_; lean_object* v_ty_2129_; lean_object* v___x_2130_; 
v_userName_2126_ = lean_ctor_get(v_decl_2125_, 2);
v_type_2127_ = lean_ctor_get(v_decl_2125_, 3);
v_bi_2128_ = lean_ctor_get_uint8(v_decl_2125_, sizeof(void*)*4);
v_ty_2129_ = lean_expr_abstract_range(v_type_2127_, v_n_2124_, v_xs_2118_);
lean_inc(v_userName_2126_);
v___x_2130_ = l_Lean_mkLambda(v_userName_2126_, v_bi_2128_, v_ty_2129_, v_x_2120_);
v_x_2119_ = v_n_2124_;
v_x_2120_ = v___x_2130_;
goto _start;
}
else
{
lean_object* v_userName_2132_; lean_object* v_type_2133_; lean_object* v_value_2134_; uint8_t v_nondep_2135_; uint8_t v___x_2136_; 
v_userName_2132_ = lean_ctor_get(v_decl_2125_, 2);
v_type_2133_ = lean_ctor_get(v_decl_2125_, 3);
v_value_2134_ = lean_ctor_get(v_decl_2125_, 4);
v_nondep_2135_ = lean_ctor_get_uint8(v_decl_2125_, sizeof(void*)*5);
v___x_2136_ = lean_expr_has_loose_bvar(v_x_2120_, v_zero_2121_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2137_; 
v___x_2137_ = lean_expr_lower_loose_bvars(v_x_2120_, v_one_2123_, v_one_2123_);
lean_dec_ref(v_x_2120_);
v_x_2119_ = v_n_2124_;
v_x_2120_ = v___x_2137_;
goto _start;
}
else
{
lean_object* v_ty_2139_; lean_object* v_val_2140_; lean_object* v___x_2141_; 
v_ty_2139_ = lean_expr_abstract_range(v_type_2133_, v_n_2124_, v_xs_2118_);
v_val_2140_ = lean_expr_abstract_range(v_value_2134_, v_n_2124_, v_xs_2118_);
lean_inc(v_userName_2132_);
v___x_2141_ = l_Lean_Expr_letE___override(v_userName_2132_, v_ty_2139_, v_val_2140_, v_x_2120_, v_nondep_2135_);
v_x_2119_ = v_n_2124_;
v_x_2120_ = v___x_2141_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1___boxed(lean_object* v_decls_2143_, lean_object* v_xs_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_){
_start:
{
lean_object* v_res_2147_; 
v_res_2147_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2143_, v_xs_2144_, v_x_2145_, v_x_2146_);
lean_dec_ref(v_xs_2144_);
lean_dec_ref(v_decls_2143_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(lean_object* v_decls_2148_, lean_object* v_xs_2149_, lean_object* v_x_2150_, lean_object* v_x_2151_){
_start:
{
lean_object* v_zero_2152_; uint8_t v_isZero_2153_; 
v_zero_2152_ = lean_unsigned_to_nat(0u);
v_isZero_2153_ = lean_nat_dec_eq(v_x_2150_, v_zero_2152_);
if (v_isZero_2153_ == 1)
{
return v_x_2151_;
}
else
{
lean_object* v_one_2154_; lean_object* v_n_2155_; lean_object* v_decl_2156_; 
v_one_2154_ = lean_unsigned_to_nat(1u);
v_n_2155_ = lean_nat_sub(v_x_2150_, v_one_2154_);
v_decl_2156_ = lean_array_fget_borrowed(v_decls_2148_, v_n_2155_);
if (lean_obj_tag(v_decl_2156_) == 0)
{
lean_object* v_userName_2157_; lean_object* v_type_2158_; uint8_t v_bi_2159_; lean_object* v_ty_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
v_userName_2157_ = lean_ctor_get(v_decl_2156_, 2);
v_type_2158_ = lean_ctor_get(v_decl_2156_, 3);
v_bi_2159_ = lean_ctor_get_uint8(v_decl_2156_, sizeof(void*)*4);
v_ty_2160_ = lean_expr_abstract_range(v_type_2158_, v_n_2155_, v_xs_2149_);
lean_inc(v_userName_2157_);
v___x_2161_ = l_Lean_mkLambda(v_userName_2157_, v_bi_2159_, v_ty_2160_, v_x_2151_);
v___x_2162_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2148_, v_xs_2149_, v_n_2155_, v___x_2161_);
return v___x_2162_;
}
else
{
lean_object* v_userName_2163_; lean_object* v_type_2164_; lean_object* v_value_2165_; uint8_t v_nondep_2166_; uint8_t v___x_2167_; 
v_userName_2163_ = lean_ctor_get(v_decl_2156_, 2);
v_type_2164_ = lean_ctor_get(v_decl_2156_, 3);
v_value_2165_ = lean_ctor_get(v_decl_2156_, 4);
v_nondep_2166_ = lean_ctor_get_uint8(v_decl_2156_, sizeof(void*)*5);
v___x_2167_ = lean_expr_has_loose_bvar(v_x_2151_, v_zero_2152_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2168_ = lean_expr_lower_loose_bvars(v_x_2151_, v_one_2154_, v_one_2154_);
lean_dec_ref(v_x_2151_);
v___x_2169_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2148_, v_xs_2149_, v_n_2155_, v___x_2168_);
return v___x_2169_;
}
else
{
lean_object* v_ty_2170_; lean_object* v_val_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; 
v_ty_2170_ = lean_expr_abstract_range(v_type_2164_, v_n_2155_, v_xs_2149_);
v_val_2171_ = lean_expr_abstract_range(v_value_2165_, v_n_2155_, v_xs_2149_);
lean_inc(v_userName_2163_);
v___x_2172_ = l_Lean_Expr_letE___override(v_userName_2163_, v_ty_2170_, v_val_2171_, v_x_2151_, v_nondep_2166_);
v___x_2173_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2148_, v_xs_2149_, v_n_2155_, v___x_2172_);
return v___x_2173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1___boxed(lean_object* v_decls_2174_, lean_object* v_xs_2175_, lean_object* v_x_2176_, lean_object* v_x_2177_){
_start:
{
lean_object* v_res_2178_; 
v_res_2178_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(v_decls_2174_, v_xs_2175_, v_x_2176_, v_x_2177_);
lean_dec(v_x_2176_);
lean_dec_ref(v_xs_2175_);
lean_dec_ref(v_decls_2174_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkLambda(lean_object* v_decls_2179_, lean_object* v_b_2180_){
_start:
{
size_t v_sz_2181_; size_t v___x_2182_; lean_object* v_xs_2183_; lean_object* v_b_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
v_sz_2181_ = lean_array_size(v_decls_2179_);
v___x_2182_ = ((size_t)0ULL);
lean_inc_ref(v_decls_2179_);
v_xs_2183_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(v_sz_2181_, v___x_2182_, v_decls_2179_);
v_b_2184_ = lean_expr_abstract(v_b_2180_, v_xs_2183_);
v___x_2185_ = lean_array_get_size(v_decls_2179_);
v___x_2186_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(v_decls_2179_, v_xs_2183_, v___x_2185_, v_b_2184_);
lean_dec_ref(v_xs_2183_);
lean_dec_ref(v_decls_2179_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkLambda___boxed(lean_object* v_decls_2187_, lean_object* v_b_2188_){
_start:
{
lean_object* v_res_2189_; 
v_res_2189_ = l_Lean_Meta_Closure_mkLambda(v_decls_2187_, v_b_2188_);
lean_dec_ref(v_b_2188_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(lean_object* v_decls_2190_, lean_object* v_xs_2191_, lean_object* v_x_2192_, lean_object* v_x_2193_){
_start:
{
lean_object* v_zero_2194_; uint8_t v_isZero_2195_; 
v_zero_2194_ = lean_unsigned_to_nat(0u);
v_isZero_2195_ = lean_nat_dec_eq(v_x_2192_, v_zero_2194_);
if (v_isZero_2195_ == 1)
{
lean_dec(v_x_2192_);
return v_x_2193_;
}
else
{
lean_object* v_one_2196_; lean_object* v_n_2197_; lean_object* v_decl_2198_; 
v_one_2196_ = lean_unsigned_to_nat(1u);
v_n_2197_ = lean_nat_sub(v_x_2192_, v_one_2196_);
lean_dec(v_x_2192_);
v_decl_2198_ = lean_array_fget_borrowed(v_decls_2190_, v_n_2197_);
if (lean_obj_tag(v_decl_2198_) == 0)
{
lean_object* v_userName_2199_; lean_object* v_type_2200_; uint8_t v_bi_2201_; lean_object* v_ty_2202_; lean_object* v___x_2203_; 
v_userName_2199_ = lean_ctor_get(v_decl_2198_, 2);
v_type_2200_ = lean_ctor_get(v_decl_2198_, 3);
v_bi_2201_ = lean_ctor_get_uint8(v_decl_2198_, sizeof(void*)*4);
v_ty_2202_ = lean_expr_abstract_range(v_type_2200_, v_n_2197_, v_xs_2191_);
lean_inc(v_userName_2199_);
v___x_2203_ = l_Lean_mkForall(v_userName_2199_, v_bi_2201_, v_ty_2202_, v_x_2193_);
v_x_2192_ = v_n_2197_;
v_x_2193_ = v___x_2203_;
goto _start;
}
else
{
lean_object* v_userName_2205_; lean_object* v_type_2206_; lean_object* v_value_2207_; uint8_t v_nondep_2208_; uint8_t v___x_2209_; 
v_userName_2205_ = lean_ctor_get(v_decl_2198_, 2);
v_type_2206_ = lean_ctor_get(v_decl_2198_, 3);
v_value_2207_ = lean_ctor_get(v_decl_2198_, 4);
v_nondep_2208_ = lean_ctor_get_uint8(v_decl_2198_, sizeof(void*)*5);
v___x_2209_ = lean_expr_has_loose_bvar(v_x_2193_, v_zero_2194_);
if (v___x_2209_ == 0)
{
lean_object* v___x_2210_; 
v___x_2210_ = lean_expr_lower_loose_bvars(v_x_2193_, v_one_2196_, v_one_2196_);
lean_dec_ref(v_x_2193_);
v_x_2192_ = v_n_2197_;
v_x_2193_ = v___x_2210_;
goto _start;
}
else
{
lean_object* v_ty_2212_; lean_object* v_val_2213_; lean_object* v___x_2214_; 
v_ty_2212_ = lean_expr_abstract_range(v_type_2206_, v_n_2197_, v_xs_2191_);
v_val_2213_ = lean_expr_abstract_range(v_value_2207_, v_n_2197_, v_xs_2191_);
lean_inc(v_userName_2205_);
v___x_2214_ = l_Lean_Expr_letE___override(v_userName_2205_, v_ty_2212_, v_val_2213_, v_x_2193_, v_nondep_2208_);
v_x_2192_ = v_n_2197_;
v_x_2193_ = v___x_2214_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0___boxed(lean_object* v_decls_2216_, lean_object* v_xs_2217_, lean_object* v_x_2218_, lean_object* v_x_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2216_, v_xs_2217_, v_x_2218_, v_x_2219_);
lean_dec_ref(v_xs_2217_);
lean_dec_ref(v_decls_2216_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(lean_object* v_decls_2221_, lean_object* v_xs_2222_, lean_object* v_x_2223_, lean_object* v_x_2224_){
_start:
{
lean_object* v_zero_2225_; uint8_t v_isZero_2226_; 
v_zero_2225_ = lean_unsigned_to_nat(0u);
v_isZero_2226_ = lean_nat_dec_eq(v_x_2223_, v_zero_2225_);
if (v_isZero_2226_ == 1)
{
return v_x_2224_;
}
else
{
lean_object* v_one_2227_; lean_object* v_n_2228_; lean_object* v_decl_2229_; 
v_one_2227_ = lean_unsigned_to_nat(1u);
v_n_2228_ = lean_nat_sub(v_x_2223_, v_one_2227_);
v_decl_2229_ = lean_array_fget_borrowed(v_decls_2221_, v_n_2228_);
if (lean_obj_tag(v_decl_2229_) == 0)
{
lean_object* v_userName_2230_; lean_object* v_type_2231_; uint8_t v_bi_2232_; lean_object* v_ty_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v_userName_2230_ = lean_ctor_get(v_decl_2229_, 2);
v_type_2231_ = lean_ctor_get(v_decl_2229_, 3);
v_bi_2232_ = lean_ctor_get_uint8(v_decl_2229_, sizeof(void*)*4);
v_ty_2233_ = lean_expr_abstract_range(v_type_2231_, v_n_2228_, v_xs_2222_);
lean_inc(v_userName_2230_);
v___x_2234_ = l_Lean_mkForall(v_userName_2230_, v_bi_2232_, v_ty_2233_, v_x_2224_);
v___x_2235_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2221_, v_xs_2222_, v_n_2228_, v___x_2234_);
return v___x_2235_;
}
else
{
lean_object* v_userName_2236_; lean_object* v_type_2237_; lean_object* v_value_2238_; uint8_t v_nondep_2239_; uint8_t v___x_2240_; 
v_userName_2236_ = lean_ctor_get(v_decl_2229_, 2);
v_type_2237_ = lean_ctor_get(v_decl_2229_, 3);
v_value_2238_ = lean_ctor_get(v_decl_2229_, 4);
v_nondep_2239_ = lean_ctor_get_uint8(v_decl_2229_, sizeof(void*)*5);
v___x_2240_ = lean_expr_has_loose_bvar(v_x_2224_, v_zero_2225_);
if (v___x_2240_ == 0)
{
lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2241_ = lean_expr_lower_loose_bvars(v_x_2224_, v_one_2227_, v_one_2227_);
lean_dec_ref(v_x_2224_);
v___x_2242_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2221_, v_xs_2222_, v_n_2228_, v___x_2241_);
return v___x_2242_;
}
else
{
lean_object* v_ty_2243_; lean_object* v_val_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v_ty_2243_ = lean_expr_abstract_range(v_type_2237_, v_n_2228_, v_xs_2222_);
v_val_2244_ = lean_expr_abstract_range(v_value_2238_, v_n_2228_, v_xs_2222_);
lean_inc(v_userName_2236_);
v___x_2245_ = l_Lean_Expr_letE___override(v_userName_2236_, v_ty_2243_, v_val_2244_, v_x_2224_, v_nondep_2239_);
v___x_2246_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2221_, v_xs_2222_, v_n_2228_, v___x_2245_);
return v___x_2246_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0___boxed(lean_object* v_decls_2247_, lean_object* v_xs_2248_, lean_object* v_x_2249_, lean_object* v_x_2250_){
_start:
{
lean_object* v_res_2251_; 
v_res_2251_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(v_decls_2247_, v_xs_2248_, v_x_2249_, v_x_2250_);
lean_dec(v_x_2249_);
lean_dec_ref(v_xs_2248_);
lean_dec_ref(v_decls_2247_);
return v_res_2251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkForall(lean_object* v_decls_2252_, lean_object* v_b_2253_){
_start:
{
size_t v_sz_2254_; size_t v___x_2255_; lean_object* v_xs_2256_; lean_object* v_b_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v_sz_2254_ = lean_array_size(v_decls_2252_);
v___x_2255_ = ((size_t)0ULL);
lean_inc_ref(v_decls_2252_);
v_xs_2256_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(v_sz_2254_, v___x_2255_, v_decls_2252_);
v_b_2257_ = lean_expr_abstract(v_b_2253_, v_xs_2256_);
v___x_2258_ = lean_array_get_size(v_decls_2252_);
v___x_2259_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(v_decls_2252_, v_xs_2256_, v___x_2258_, v_b_2257_);
lean_dec_ref(v_xs_2256_);
lean_dec_ref(v_decls_2252_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkForall___boxed(lean_object* v_decls_2260_, lean_object* v_b_2261_){
_start:
{
lean_object* v_res_2262_; 
v_res_2262_ = l_Lean_Meta_Closure_mkForall(v_decls_2260_, v_b_2261_);
lean_dec_ref(v_b_2261_);
return v_res_2262_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2263_; 
v___x_2263_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2263_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2264_; lean_object* v___x_2265_; 
v___x_2264_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2265_, 0, v___x_2264_);
return v___x_2265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg(){
_start:
{
lean_object* v___x_2267_; 
v___x_2267_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1);
return v___x_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___boxed(lean_object* v___dummy_2268_){
_start:
{
lean_object* v_res_2269_; 
v_res_2269_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg();
return v_res_2269_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg();
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1(lean_object* v_00_u03b2_2271_){
_start:
{
lean_object* v___x_2272_; 
v___x_2272_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0);
return v___x_2272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(lean_object* v_a_2273_, lean_object* v_cache_2274_, lean_object* v_a_x3f_2275_){
_start:
{
lean_object* v___x_2277_; lean_object* v_mctx_2278_; lean_object* v_zetaDeltaFVarIds_2279_; lean_object* v_postponed_2280_; lean_object* v_diag_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2291_; 
v___x_2277_ = lean_st_ref_take(v_a_2273_);
v_mctx_2278_ = lean_ctor_get(v___x_2277_, 0);
v_zetaDeltaFVarIds_2279_ = lean_ctor_get(v___x_2277_, 2);
v_postponed_2280_ = lean_ctor_get(v___x_2277_, 3);
v_diag_2281_ = lean_ctor_get(v___x_2277_, 4);
v_isSharedCheck_2291_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2291_ == 0)
{
lean_object* v_unused_2292_; 
v_unused_2292_ = lean_ctor_get(v___x_2277_, 1);
lean_dec(v_unused_2292_);
v___x_2283_ = v___x_2277_;
v_isShared_2284_ = v_isSharedCheck_2291_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_diag_2281_);
lean_inc(v_postponed_2280_);
lean_inc(v_zetaDeltaFVarIds_2279_);
lean_inc(v_mctx_2278_);
lean_dec(v___x_2277_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2291_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v___x_2285_; lean_object* v___x_2287_; 
v___x_2285_ = lean_box(0);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 1, v_cache_2274_);
v___x_2287_ = v___x_2283_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_mctx_2278_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_cache_2274_);
lean_ctor_set(v_reuseFailAlloc_2290_, 2, v_zetaDeltaFVarIds_2279_);
lean_ctor_set(v_reuseFailAlloc_2290_, 3, v_postponed_2280_);
lean_ctor_set(v_reuseFailAlloc_2290_, 4, v_diag_2281_);
v___x_2287_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
lean_object* v___x_2288_; uint8_t v_tag_2289_; 
v___x_2288_ = lean_st_ref_put(v_a_2273_, v___x_2287_);
v_tag_2289_ = 0;
struct lean_results_1 _res = {v___x_2285_, v_tag_2289_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0___boxed(lean_object* v_a_2293_, lean_object* v_cache_2294_, lean_object* v_a_x3f_2295_, lean_object* v___y_2296_){
_start:
{
lean_object* v_res_2297_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(v_a_2293_, v_cache_2294_, v_a_x3f_2295_);
v_res_2297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2297_, 0, _res.v0);
}
lean_dec(v_a_x3f_2295_);
lean_dec(v_a_2293_);
return v_res_2297_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(lean_object* v_a_2298_, lean_object* v_zetaDeltaFVarIds_2299_, lean_object* v_a_x3f_2300_){
_start:
{
lean_object* v___x_2302_; lean_object* v_mctx_2303_; lean_object* v_cache_2304_; lean_object* v_postponed_2305_; lean_object* v_diag_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2316_; 
v___x_2302_ = lean_st_ref_take(v_a_2298_);
v_mctx_2303_ = lean_ctor_get(v___x_2302_, 0);
v_cache_2304_ = lean_ctor_get(v___x_2302_, 1);
v_postponed_2305_ = lean_ctor_get(v___x_2302_, 3);
v_diag_2306_ = lean_ctor_get(v___x_2302_, 4);
v_isSharedCheck_2316_ = !lean_is_exclusive(v___x_2302_);
if (v_isSharedCheck_2316_ == 0)
{
lean_object* v_unused_2317_; 
v_unused_2317_ = lean_ctor_get(v___x_2302_, 2);
lean_dec(v_unused_2317_);
v___x_2308_ = v___x_2302_;
v_isShared_2309_ = v_isSharedCheck_2316_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_diag_2306_);
lean_inc(v_postponed_2305_);
lean_inc(v_cache_2304_);
lean_inc(v_mctx_2303_);
lean_dec(v___x_2302_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2316_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2310_; lean_object* v___x_2312_; 
v___x_2310_ = lean_box(0);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 2, v_zetaDeltaFVarIds_2299_);
v___x_2312_ = v___x_2308_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v_mctx_2303_);
lean_ctor_set(v_reuseFailAlloc_2315_, 1, v_cache_2304_);
lean_ctor_set(v_reuseFailAlloc_2315_, 2, v_zetaDeltaFVarIds_2299_);
lean_ctor_set(v_reuseFailAlloc_2315_, 3, v_postponed_2305_);
lean_ctor_set(v_reuseFailAlloc_2315_, 4, v_diag_2306_);
v___x_2312_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
lean_object* v___x_2313_; uint8_t v_tag_2314_; 
v___x_2313_ = lean_st_ref_put(v_a_2298_, v___x_2312_);
v_tag_2314_ = 0;
struct lean_results_1 _res = {v___x_2310_, v_tag_2314_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1___boxed(lean_object* v_a_2318_, lean_object* v_zetaDeltaFVarIds_2319_, lean_object* v_a_x3f_2320_, lean_object* v___y_2321_){
_start:
{
lean_object* v_res_2322_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(v_a_2318_, v_zetaDeltaFVarIds_2319_, v_a_x3f_2320_);
v_res_2322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2322_, 0, _res.v0);
}
lean_dec(v_a_x3f_2320_);
lean_dec(v_a_2318_);
return v_res_2322_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2323_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2324_, 0, v___x_2323_);
return v___x_2324_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_2326_; 
v___x_2326_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0);
return v___x_2326_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_2327_){
_start:
{
lean_object* v_res_2328_; 
v_res_2328_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg();
return v_res_2328_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0(void){
_start:
{
lean_object* v___x_2329_; 
v___x_2329_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg();
return v___x_2329_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1(void){
_start:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2330_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
return v___x_2331_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2(void){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___x_2332_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1);
v___x_2333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2333_, 0, v___x_2332_);
lean_ctor_set(v___x_2333_, 1, v___x_2332_);
return v___x_2333_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3(void){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2334_ = lean_unsigned_to_nat(0u);
v___x_2335_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1);
v___x_2336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2336_, 0, v___x_2335_);
lean_ctor_set(v___x_2336_, 1, v___x_2335_);
lean_ctor_set(v___x_2336_, 2, v___x_2334_);
return v___x_2336_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4(void){
_start:
{
lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2337_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0);
v___x_2338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2338_, 0, v___x_2337_);
lean_ctor_set(v___x_2338_, 1, v___x_2337_);
return v___x_2338_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5(void){
_start:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2339_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0);
v___x_2340_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4);
v___x_2341_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3);
v___x_2342_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2);
v___x_2343_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1);
v___x_2344_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
v___x_2345_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2344_);
lean_ctor_set(v___x_2345_, 1, v___x_2343_);
lean_ctor_set(v___x_2345_, 2, v___x_2342_);
lean_ctor_set(v___x_2345_, 3, v___x_2343_);
lean_ctor_set(v___x_2345_, 4, v___x_2343_);
lean_ctor_set(v___x_2345_, 5, v___x_2343_);
lean_ctor_set(v___x_2345_, 6, v___x_2341_);
lean_ctor_set(v___x_2345_, 7, v___x_2340_);
lean_ctor_set(v___x_2345_, 8, v___x_2339_);
return v___x_2345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosureAux(lean_object* v_type_2346_, lean_object* v_value_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v_cache_2357_; lean_object* v_a_2359_; lean_object* v___x_2364_; lean_object* v_mctx_2365_; lean_object* v_zetaDeltaFVarIds_2366_; lean_object* v_postponed_2367_; lean_object* v_diag_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2421_; 
v___x_2355_ = lean_box(1);
v___x_2356_ = lean_st_ref_get(v_a_2351_);
v_cache_2357_ = lean_ctor_get(v___x_2356_, 1);
lean_inc_ref(v_cache_2357_);
lean_dec(v___x_2356_);
v___x_2364_ = lean_st_ref_take(v_a_2351_);
v_mctx_2365_ = lean_ctor_get(v___x_2364_, 0);
v_zetaDeltaFVarIds_2366_ = lean_ctor_get(v___x_2364_, 2);
v_postponed_2367_ = lean_ctor_get(v___x_2364_, 3);
v_diag_2368_ = lean_ctor_get(v___x_2364_, 4);
v_isSharedCheck_2421_ = !lean_is_exclusive(v___x_2364_);
if (v_isSharedCheck_2421_ == 0)
{
lean_object* v_unused_2422_; 
v_unused_2422_ = lean_ctor_get(v___x_2364_, 1);
lean_dec(v_unused_2422_);
v___x_2370_ = v___x_2364_;
v_isShared_2371_ = v_isSharedCheck_2421_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_diag_2368_);
lean_inc(v_postponed_2367_);
lean_inc(v_zetaDeltaFVarIds_2366_);
lean_inc(v_mctx_2365_);
lean_dec(v___x_2364_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2421_;
goto v_resetjp_2369_;
}
v___jp_2358_:
{
lean_object* v___x_2360_; lean_object* v___y_2361_; uint8_t v___y_2362_; uint8_t v_tag_2363_; 
v___x_2360_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(v_a_2351_, v_cache_2357_, v___x_2360_);
v___y_2361_ = _res.v0;
v___y_2362_ = _res.v1;
}
lean_dec(v___y_2361_);
v_tag_2363_ = 1;
struct lean_results_1 _res = {v_a_2359_, v_tag_2363_};
return _res;
}
v_resetjp_2369_:
{
lean_object* v___x_2372_; lean_object* v___x_2374_; 
v___x_2372_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5);
if (v_isShared_2371_ == 0)
{
lean_ctor_set(v___x_2370_, 1, v___x_2372_);
v___x_2374_ = v___x_2370_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_mctx_2365_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v___x_2372_);
lean_ctor_set(v_reuseFailAlloc_2420_, 2, v_zetaDeltaFVarIds_2366_);
lean_ctor_set(v_reuseFailAlloc_2420_, 3, v_postponed_2367_);
lean_ctor_set(v_reuseFailAlloc_2420_, 4, v_diag_2368_);
v___x_2374_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
lean_object* v___x_2375_; lean_object* v_keyedConfig_2376_; lean_object* v_zetaDeltaSet_2377_; lean_object* v_lctx_2378_; lean_object* v_localInstances_2379_; lean_object* v_defEqCtx_x3f_2380_; lean_object* v_synthPendingDepth_2381_; lean_object* v_customCanUnfoldPredicate_x3f_2382_; uint8_t v_univApprox_2383_; uint8_t v_inTypeClassResolution_2384_; uint8_t v_cacheInferType_2385_; uint8_t v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v_mctx_2389_; lean_object* v_cache_2390_; lean_object* v_zetaDeltaFVarIds_2391_; lean_object* v_postponed_2392_; lean_object* v_diag_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2419_; 
v___x_2375_ = lean_st_ref_put(v_a_2351_, v___x_2374_);
v_keyedConfig_2376_ = lean_ctor_get(v_a_2350_, 0);
v_zetaDeltaSet_2377_ = lean_ctor_get(v_a_2350_, 1);
v_lctx_2378_ = lean_ctor_get(v_a_2350_, 2);
v_localInstances_2379_ = lean_ctor_get(v_a_2350_, 3);
v_defEqCtx_x3f_2380_ = lean_ctor_get(v_a_2350_, 4);
v_synthPendingDepth_2381_ = lean_ctor_get(v_a_2350_, 5);
v_customCanUnfoldPredicate_x3f_2382_ = lean_ctor_get(v_a_2350_, 6);
v_univApprox_2383_ = lean_ctor_get_uint8(v_a_2350_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2384_ = lean_ctor_get_uint8(v_a_2350_, sizeof(void*)*7 + 2);
v_cacheInferType_2385_ = lean_ctor_get_uint8(v_a_2350_, sizeof(void*)*7 + 3);
v___x_2386_ = 1;
lean_inc(v_customCanUnfoldPredicate_x3f_2382_);
lean_inc(v_synthPendingDepth_2381_);
lean_inc(v_defEqCtx_x3f_2380_);
lean_inc_ref(v_localInstances_2379_);
lean_inc_ref(v_lctx_2378_);
lean_inc(v_zetaDeltaSet_2377_);
lean_inc_ref(v_keyedConfig_2376_);
v___x_2387_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2387_, 0, v_keyedConfig_2376_);
lean_ctor_set(v___x_2387_, 1, v_zetaDeltaSet_2377_);
lean_ctor_set(v___x_2387_, 2, v_lctx_2378_);
lean_ctor_set(v___x_2387_, 3, v_localInstances_2379_);
lean_ctor_set(v___x_2387_, 4, v_defEqCtx_x3f_2380_);
lean_ctor_set(v___x_2387_, 5, v_synthPendingDepth_2381_);
lean_ctor_set(v___x_2387_, 6, v_customCanUnfoldPredicate_x3f_2382_);
lean_ctor_set_uint8(v___x_2387_, sizeof(void*)*7, v___x_2386_);
lean_ctor_set_uint8(v___x_2387_, sizeof(void*)*7 + 1, v_univApprox_2383_);
lean_ctor_set_uint8(v___x_2387_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2384_);
lean_ctor_set_uint8(v___x_2387_, sizeof(void*)*7 + 3, v_cacheInferType_2385_);
v___x_2388_ = lean_st_ref_take(v_a_2351_);
v_mctx_2389_ = lean_ctor_get(v___x_2388_, 0);
v_cache_2390_ = lean_ctor_get(v___x_2388_, 1);
v_zetaDeltaFVarIds_2391_ = lean_ctor_get(v___x_2388_, 2);
v_postponed_2392_ = lean_ctor_get(v___x_2388_, 3);
v_diag_2393_ = lean_ctor_get(v___x_2388_, 4);
v_isSharedCheck_2419_ = !lean_is_exclusive(v___x_2388_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2395_ = v___x_2388_;
v_isShared_2396_ = v_isSharedCheck_2419_;
goto v_resetjp_2394_;
}
else
{
lean_inc(v_diag_2393_);
lean_inc(v_postponed_2392_);
lean_inc(v_zetaDeltaFVarIds_2391_);
lean_inc(v_cache_2390_);
lean_inc(v_mctx_2389_);
lean_dec(v___x_2388_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2419_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v_a_2398_; lean_object* v___x_2403_; 
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 2, v___x_2355_);
v___x_2403_ = v___x_2395_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v_mctx_2389_);
lean_ctor_set(v_reuseFailAlloc_2418_, 1, v_cache_2390_);
lean_ctor_set(v_reuseFailAlloc_2418_, 2, v___x_2355_);
lean_ctor_set(v_reuseFailAlloc_2418_, 3, v_postponed_2392_);
lean_ctor_set(v_reuseFailAlloc_2418_, 4, v_diag_2393_);
v___x_2403_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2402_;
}
v___jp_2397_:
{
lean_object* v___x_2399_; lean_object* v___y_2400_; uint8_t v___y_2401_; 
v___x_2399_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(v_a_2351_, v_zetaDeltaFVarIds_2391_, v___x_2399_);
v___y_2400_ = _res.v0;
v___y_2401_ = _res.v1;
}
lean_dec(v___y_2400_);
v_a_2359_ = v_a_2398_;
goto v___jp_2358_;
}
v_reusejp_2402_:
{
lean_object* v___x_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; 
v___x_2404_ = lean_st_ref_put(v_a_2351_, v___x_2403_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExpr(v_type_2346_, v_a_2348_, v_a_2349_, v___x_2387_, v_a_2351_, v_a_2352_, v_a_2353_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
if (v___y_2406_ == 0)
{
lean_object* v___y_2407_; uint8_t v___y_2408_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_collectExpr(v_value_2347_, v_a_2348_, v_a_2349_, v___x_2387_, v_a_2351_, v_a_2352_, v_a_2353_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
lean_object* v___y_2409_; uint8_t v___y_2410_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_process(v_a_2348_, v_a_2349_, v___x_2387_, v_a_2351_, v_a_2352_, v_a_2353_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
lean_dec_ref_known(v___x_2387_, 7);
if (v___y_2410_ == 0)
{
lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___y_2413_; uint8_t v___y_2414_; lean_object* v___y_2415_; uint8_t v___y_2416_; uint8_t v_tag_2417_; 
lean_dec(v___y_2409_);
v___x_2411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2411_, 0, v___y_2405_);
lean_ctor_set(v___x_2411_, 1, v___y_2407_);
lean_inc_ref(v___x_2411_);
v___x_2412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(v_a_2351_, v_zetaDeltaFVarIds_2391_, v___x_2412_);
v___y_2413_ = _res.v0;
v___y_2414_ = _res.v1;
}
lean_dec(v___y_2413_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(v_a_2351_, v_cache_2357_, v___x_2412_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
lean_dec_ref_known(v___x_2412_, 1);
lean_dec(v___y_2415_);
v_tag_2417_ = 0;
struct lean_results_1 _res = {v___x_2411_, v_tag_2417_};
return _res;
}
else
{
lean_dec(v___y_2407_);
lean_dec(v___y_2405_);
v_a_2398_ = v___y_2409_;
goto v___jp_2397_;
}
}
else
{
lean_dec(v___y_2405_);
lean_dec_ref_known(v___x_2387_, 7);
v_a_2398_ = v___y_2407_;
goto v___jp_2397_;
}
}
else
{
lean_dec_ref_known(v___x_2387_, 7);
lean_dec_ref(v_value_2347_);
v_a_2398_ = v___y_2405_;
goto v___jp_2397_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___boxed(lean_object* v_type_2423_, lean_object* v_value_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
lean_object* v_res_2432_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux(v_type_2423_, v_value_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_);
v_res_2432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2432_, 0, _res.v0);
}
lean_dec(v_a_2430_);
lean_dec_ref(v_a_2429_);
lean_dec(v_a_2428_);
lean_dec_ref(v_a_2427_);
lean_dec(v_a_2426_);
lean_dec_ref(v_a_2425_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0(lean_object* v_00_u03b2_2433_){
_start:
{
lean_object* v___x_2434_; 
v___x_2434_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
return v___x_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg(){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg___boxed(lean_object* v___dummy_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg();
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0(lean_object* v_00_u03b2_2439_){
_start:
{
lean_object* v___x_2440_; 
v___x_2440_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
return v___x_2440_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0(void){
_start:
{
lean_object* v___x_2441_; 
v___x_2441_ = l_instMonadEIO___redArg();
return v___x_2441_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(lean_object* v_msg_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_){
_start:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v_toApplicative_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2492_; 
v___x_2449_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0, &l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0);
v___x_2450_ = l_StateRefT_x27_instMonad___redArg(v___x_2449_);
v_toApplicative_2451_ = lean_ctor_get(v___x_2450_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2450_);
if (v_isSharedCheck_2492_ == 0)
{
lean_object* v_unused_2493_; 
v_unused_2493_ = lean_ctor_get(v___x_2450_, 1);
lean_dec(v_unused_2493_);
v___x_2453_ = v___x_2450_;
v_isShared_2454_ = v_isSharedCheck_2492_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_toApplicative_2451_);
lean_dec(v___x_2450_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2492_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v_toFunctor_2455_; lean_object* v_toSeq_2456_; lean_object* v_toSeqLeft_2457_; lean_object* v_toSeqRight_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2490_; 
v_toFunctor_2455_ = lean_ctor_get(v_toApplicative_2451_, 0);
v_toSeq_2456_ = lean_ctor_get(v_toApplicative_2451_, 2);
v_toSeqLeft_2457_ = lean_ctor_get(v_toApplicative_2451_, 3);
v_toSeqRight_2458_ = lean_ctor_get(v_toApplicative_2451_, 4);
v_isSharedCheck_2490_ = !lean_is_exclusive(v_toApplicative_2451_);
if (v_isSharedCheck_2490_ == 0)
{
lean_object* v_unused_2491_; 
v_unused_2491_ = lean_ctor_get(v_toApplicative_2451_, 1);
lean_dec(v_unused_2491_);
v___x_2460_ = v_toApplicative_2451_;
v_isShared_2461_ = v_isSharedCheck_2490_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_toSeqRight_2458_);
lean_inc(v_toSeqLeft_2457_);
lean_inc(v_toSeq_2456_);
lean_inc(v_toFunctor_2455_);
lean_dec(v_toApplicative_2451_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2490_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___f_2462_; lean_object* v___f_2463_; lean_object* v___f_2464_; lean_object* v___f_2465_; lean_object* v___x_2466_; lean_object* v___f_2467_; lean_object* v___f_2468_; lean_object* v___f_2469_; lean_object* v___x_2471_; 
v___f_2462_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__1));
v___f_2463_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__2));
lean_inc_ref(v_toFunctor_2455_);
v___f_2464_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2464_, 0, v_toFunctor_2455_);
v___f_2465_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2465_, 0, v_toFunctor_2455_);
v___x_2466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___f_2464_);
lean_ctor_set(v___x_2466_, 1, v___f_2465_);
v___f_2467_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2467_, 0, v_toSeqRight_2458_);
v___f_2468_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2468_, 0, v_toSeqLeft_2457_);
v___f_2469_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2469_, 0, v_toSeq_2456_);
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 4, v___f_2467_);
lean_ctor_set(v___x_2460_, 3, v___f_2468_);
lean_ctor_set(v___x_2460_, 2, v___f_2469_);
lean_ctor_set(v___x_2460_, 1, v___f_2462_);
lean_ctor_set(v___x_2460_, 0, v___x_2466_);
v___x_2471_ = v___x_2460_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v___x_2466_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v___f_2462_);
lean_ctor_set(v_reuseFailAlloc_2489_, 2, v___f_2469_);
lean_ctor_set(v_reuseFailAlloc_2489_, 3, v___f_2468_);
lean_ctor_set(v_reuseFailAlloc_2489_, 4, v___f_2467_);
v___x_2471_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
lean_object* v___x_2473_; 
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 1, v___f_2463_);
lean_ctor_set(v___x_2453_, 0, v___x_2471_);
v___x_2473_ = v___x_2453_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2488_; 
v_reuseFailAlloc_2488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2488_, 0, v___x_2471_);
lean_ctor_set(v_reuseFailAlloc_2488_, 1, v___f_2463_);
v___x_2473_ = v_reuseFailAlloc_2488_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
lean_object* v___f_2474_; lean_object* v___f_2475_; lean_object* v___f_2476_; lean_object* v___f_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_9287__overap_2486_; lean_object* v___x_2487_; 
lean_inc_ref_n(v___x_2473_, 6);
v___f_2474_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2474_, 0, v___x_2473_);
v___f_2475_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2475_, 0, v___x_2473_);
v___f_2476_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2476_, 0, v___x_2473_);
v___f_2477_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2477_, 0, v___x_2473_);
v___x_2478_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2478_, 0, lean_box(0));
lean_closure_set(v___x_2478_, 1, lean_box(0));
lean_closure_set(v___x_2478_, 2, v___x_2473_);
v___x_2479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2478_);
lean_ctor_set(v___x_2479_, 1, v___f_2474_);
v___x_2480_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2480_, 0, lean_box(0));
lean_closure_set(v___x_2480_, 1, lean_box(0));
lean_closure_set(v___x_2480_, 2, v___x_2473_);
v___x_2481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2481_, 0, v___x_2479_);
lean_ctor_set(v___x_2481_, 1, v___x_2480_);
lean_ctor_set(v___x_2481_, 2, v___f_2475_);
lean_ctor_set(v___x_2481_, 3, v___f_2476_);
lean_ctor_set(v___x_2481_, 4, v___f_2477_);
v___x_2482_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2482_, 0, lean_box(0));
lean_closure_set(v___x_2482_, 1, lean_box(0));
lean_closure_set(v___x_2482_, 2, v___x_2473_);
v___x_2483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2483_, 0, v___x_2481_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
v___x_2484_ = lean_box(0);
v___x_2485_ = l_instInhabitedOfMonad___redArg(v___x_2483_, v___x_2484_);
v___x_9287__overap_2486_ = lean_panic_fn_borrowed(v___x_2485_, v_msg_2444_);
lean_dec(v___x_2485_);
lean_inc(v___y_2447_);
lean_inc_ref(v___y_2446_);
v___x_2487_ = lean_apply_4(v___x_9287__overap_2486_, v___y_2445_, v___y_2446_, v___y_2447_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2487_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2487_);
lean_dec_ref(v___x_2487_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___boxed(lean_object* v_msg_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_){
_start:
{
lean_object* v_res_2499_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(v_msg_2494_, v___y_2495_, v___y_2496_, v___y_2497_);
v_res_2499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2499_, 0, _res.v0);
}
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
return v_res_2499_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(lean_object* v_a_2500_, lean_object* v_x_2501_){
_start:
{
if (!lean_is_scalar(v_x_2501_))
{
lean_object* v_key_2503_; lean_object* v_tail_2504_; uint8_t v___x_2505_; 
v_key_2503_ = lean_ctor_get(v_x_2501_, 0);
v_tail_2504_ = lean_ctor_get(v_x_2501_, 2);
v___x_2505_ = l_Lean_instBEqFVarId_beq(v_key_2503_, v_a_2500_);
if (v___x_2505_ == 0)
{
v_x_2501_ = v_tail_2504_;
goto _start;
}
else
{
return v___x_2505_;
}
}
else
{
uint8_t v___x_2502_; 
v___x_2502_ = 0;
return v___x_2502_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg___boxed(lean_object* v_a_2507_, lean_object* v_x_2508_){
_start:
{
uint8_t v_res_2509_; lean_object* v_r_2510_; 
v_res_2509_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_2507_, v_x_2508_);
lean_dec(v_x_2508_);
lean_dec(v_a_2507_);
v_r_2510_ = lean_box(v_res_2509_);
return v_r_2510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(lean_object* v_x_2511_, lean_object* v_x_2512_){
_start:
{
if (!lean_is_scalar(v_x_2512_))
{
lean_object* v_key_2513_; lean_object* v_value_2514_; lean_object* v_tail_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2538_; 
v_key_2513_ = lean_ctor_get(v_x_2512_, 0);
v_value_2514_ = lean_ctor_get(v_x_2512_, 1);
v_tail_2515_ = lean_ctor_get(v_x_2512_, 2);
v_isSharedCheck_2538_ = !lean_is_exclusive(v_x_2512_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2517_ = v_x_2512_;
v_isShared_2518_ = v_isSharedCheck_2538_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_tail_2515_);
lean_inc(v_value_2514_);
lean_inc(v_key_2513_);
lean_dec(v_x_2512_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2538_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2519_; uint64_t v___x_2520_; uint64_t v___x_2521_; uint64_t v___x_2522_; uint64_t v_fold_2523_; uint64_t v___x_2524_; uint64_t v___x_2525_; uint64_t v___x_2526_; size_t v___x_2527_; size_t v___x_2528_; size_t v___x_2529_; size_t v___x_2530_; size_t v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2534_; 
v___x_2519_ = lean_array_get_size(v_x_2511_);
v___x_2520_ = l_Lean_instHashableFVarId_hash(v_key_2513_);
v___x_2521_ = 32ULL;
v___x_2522_ = lean_uint64_shift_right(v___x_2520_, v___x_2521_);
v_fold_2523_ = lean_uint64_xor(v___x_2520_, v___x_2522_);
v___x_2524_ = 16ULL;
v___x_2525_ = lean_uint64_shift_right(v_fold_2523_, v___x_2524_);
v___x_2526_ = lean_uint64_xor(v_fold_2523_, v___x_2525_);
v___x_2527_ = lean_uint64_to_usize(v___x_2526_);
v___x_2528_ = lean_usize_of_nat(v___x_2519_);
v___x_2529_ = ((size_t)1ULL);
v___x_2530_ = lean_usize_sub(v___x_2528_, v___x_2529_);
v___x_2531_ = lean_usize_land(v___x_2527_, v___x_2530_);
v___x_2532_ = lean_array_uget_borrowed(v_x_2511_, v___x_2531_);
lean_inc(v___x_2532_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 2, v___x_2532_);
v___x_2534_ = v___x_2517_;
goto v_reusejp_2533_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_key_2513_);
lean_ctor_set(v_reuseFailAlloc_2537_, 1, v_value_2514_);
lean_ctor_set(v_reuseFailAlloc_2537_, 2, v___x_2532_);
v___x_2534_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2533_;
}
v_reusejp_2533_:
{
lean_object* v___x_2535_; 
v___x_2535_ = lean_array_uset(v_x_2511_, v___x_2531_, v___x_2534_);
v_x_2511_ = v___x_2535_;
v_x_2512_ = v_tail_2515_;
goto _start;
}
}
}
else
{
return v_x_2511_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(lean_object* v_i_2539_, lean_object* v_source_2540_, lean_object* v_target_2541_){
_start:
{
lean_object* v___x_2542_; uint8_t v___x_2543_; 
v___x_2542_ = lean_array_get_size(v_source_2540_);
v___x_2543_ = lean_nat_dec_lt(v_i_2539_, v___x_2542_);
if (v___x_2543_ == 0)
{
lean_dec_ref(v_source_2540_);
lean_dec(v_i_2539_);
return v_target_2541_;
}
else
{
lean_object* v_xs_2544_; lean_object* v_es_2545_; lean_object* v___x_2546_; lean_object* v_source_2547_; lean_object* v_target_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; 
v_xs_2544_ = lean_ensure_exclusive_array(v_source_2540_);
v_es_2545_ = lean_array_fget_borrowed(v_xs_2544_, v_i_2539_);
v___x_2546_ = lean_box(0);
v_source_2547_ = lean_array_fset_exclusive_no_dec(v_xs_2544_, v_i_2539_, v___x_2546_);
v_target_2548_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(v_target_2541_, v_es_2545_);
v___x_2549_ = lean_unsigned_to_nat(1u);
v___x_2550_ = lean_nat_add(v_i_2539_, v___x_2549_);
lean_dec(v_i_2539_);
v_i_2539_ = v___x_2550_;
v_source_2540_ = v_source_2547_;
v_target_2541_ = v_target_2548_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(lean_object* v_data_2552_){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v_nbuckets_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2553_ = lean_array_get_size(v_data_2552_);
v___x_2554_ = lean_unsigned_to_nat(2u);
v_nbuckets_2555_ = lean_nat_mul(v___x_2553_, v___x_2554_);
v___x_2556_ = lean_unsigned_to_nat(0u);
v___x_2557_ = lean_box(0);
v___x_2558_ = lean_mk_array(v_nbuckets_2555_, v___x_2557_);
v___x_2559_ = lean_array_propagate_mark(v_data_2552_, v___x_2558_);
v___x_2560_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(v___x_2556_, v_data_2552_, v___x_2559_);
return v___x_2560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(lean_object* v_m_2561_, lean_object* v_a_2562_, lean_object* v_b_2563_){
_start:
{
lean_object* v_size_2564_; lean_object* v_buckets_2565_; lean_object* v___x_2566_; uint64_t v___x_2567_; uint64_t v___x_2568_; uint64_t v___x_2569_; uint64_t v_fold_2570_; uint64_t v___x_2571_; uint64_t v___x_2572_; uint64_t v___x_2573_; size_t v___x_2574_; size_t v___x_2575_; size_t v___x_2576_; size_t v___x_2577_; size_t v___x_2578_; lean_object* v_bkt_2579_; uint8_t v___x_2580_; 
v_size_2564_ = lean_ctor_get(v_m_2561_, 0);
v_buckets_2565_ = lean_ctor_get(v_m_2561_, 1);
v___x_2566_ = lean_array_get_size(v_buckets_2565_);
v___x_2567_ = l_Lean_instHashableFVarId_hash(v_a_2562_);
v___x_2568_ = 32ULL;
v___x_2569_ = lean_uint64_shift_right(v___x_2567_, v___x_2568_);
v_fold_2570_ = lean_uint64_xor(v___x_2567_, v___x_2569_);
v___x_2571_ = 16ULL;
v___x_2572_ = lean_uint64_shift_right(v_fold_2570_, v___x_2571_);
v___x_2573_ = lean_uint64_xor(v_fold_2570_, v___x_2572_);
v___x_2574_ = lean_uint64_to_usize(v___x_2573_);
v___x_2575_ = lean_usize_of_nat(v___x_2566_);
v___x_2576_ = ((size_t)1ULL);
v___x_2577_ = lean_usize_sub(v___x_2575_, v___x_2576_);
v___x_2578_ = lean_usize_land(v___x_2574_, v___x_2577_);
v_bkt_2579_ = lean_array_uget_borrowed(v_buckets_2565_, v___x_2578_);
v___x_2580_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_2562_, v_bkt_2579_);
if (v___x_2580_ == 0)
{
lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2601_; 
lean_inc_ref(v_buckets_2565_);
lean_inc(v_size_2564_);
v_isSharedCheck_2601_ = !lean_is_exclusive(v_m_2561_);
if (v_isSharedCheck_2601_ == 0)
{
lean_object* v_unused_2602_; lean_object* v_unused_2603_; 
v_unused_2602_ = lean_ctor_get(v_m_2561_, 1);
lean_dec(v_unused_2602_);
v_unused_2603_ = lean_ctor_get(v_m_2561_, 0);
lean_dec(v_unused_2603_);
v___x_2582_ = v_m_2561_;
v_isShared_2583_ = v_isSharedCheck_2601_;
goto v_resetjp_2581_;
}
else
{
lean_dec(v_m_2561_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2601_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v___x_2584_; lean_object* v_size_x27_2585_; lean_object* v___x_2586_; lean_object* v_buckets_x27_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; uint8_t v___x_2593_; 
v___x_2584_ = lean_unsigned_to_nat(1u);
v_size_x27_2585_ = lean_nat_add(v_size_2564_, v___x_2584_);
lean_dec(v_size_2564_);
lean_inc(v_bkt_2579_);
v___x_2586_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2586_, 0, v_a_2562_);
lean_ctor_set(v___x_2586_, 1, v_b_2563_);
lean_ctor_set(v___x_2586_, 2, v_bkt_2579_);
v_buckets_x27_2587_ = lean_array_uset(v_buckets_2565_, v___x_2578_, v___x_2586_);
v___x_2588_ = lean_unsigned_to_nat(4u);
v___x_2589_ = lean_nat_mul(v_size_x27_2585_, v___x_2588_);
v___x_2590_ = lean_unsigned_to_nat(3u);
v___x_2591_ = lean_nat_div(v___x_2589_, v___x_2590_);
lean_dec(v___x_2589_);
v___x_2592_ = lean_array_get_size(v_buckets_x27_2587_);
v___x_2593_ = lean_nat_dec_le(v___x_2591_, v___x_2592_);
lean_dec(v___x_2591_);
if (v___x_2593_ == 0)
{
lean_object* v_val_2594_; lean_object* v___x_2596_; 
v_val_2594_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(v_buckets_x27_2587_);
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 1, v_val_2594_);
lean_ctor_set(v___x_2582_, 0, v_size_x27_2585_);
v___x_2596_ = v___x_2582_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v_size_x27_2585_);
lean_ctor_set(v_reuseFailAlloc_2597_, 1, v_val_2594_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
else
{
lean_object* v___x_2599_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 1, v_buckets_x27_2587_);
lean_ctor_set(v___x_2582_, 0, v_size_x27_2585_);
v___x_2599_ = v___x_2582_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2600_; 
v_reuseFailAlloc_2600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2600_, 0, v_size_x27_2585_);
lean_ctor_set(v_reuseFailAlloc_2600_, 1, v_buckets_x27_2587_);
v___x_2599_ = v_reuseFailAlloc_2600_;
goto v_reusejp_2598_;
}
v_reusejp_2598_:
{
return v___x_2599_;
}
}
}
}
else
{
lean_dec(v_b_2563_);
lean_dec(v_a_2562_);
return v_m_2561_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(lean_object* v_m_2604_, lean_object* v_a_2605_){
_start:
{
lean_object* v_buckets_2606_; lean_object* v___x_2607_; uint64_t v___x_2608_; uint64_t v___x_2609_; uint64_t v___x_2610_; uint64_t v_fold_2611_; uint64_t v___x_2612_; uint64_t v___x_2613_; uint64_t v___x_2614_; size_t v___x_2615_; size_t v___x_2616_; size_t v___x_2617_; size_t v___x_2618_; size_t v___x_2619_; lean_object* v___x_2620_; uint8_t v___x_2621_; 
v_buckets_2606_ = lean_ctor_get(v_m_2604_, 1);
v___x_2607_ = lean_array_get_size(v_buckets_2606_);
v___x_2608_ = l_Lean_instHashableFVarId_hash(v_a_2605_);
v___x_2609_ = 32ULL;
v___x_2610_ = lean_uint64_shift_right(v___x_2608_, v___x_2609_);
v_fold_2611_ = lean_uint64_xor(v___x_2608_, v___x_2610_);
v___x_2612_ = 16ULL;
v___x_2613_ = lean_uint64_shift_right(v_fold_2611_, v___x_2612_);
v___x_2614_ = lean_uint64_xor(v_fold_2611_, v___x_2613_);
v___x_2615_ = lean_uint64_to_usize(v___x_2614_);
v___x_2616_ = lean_usize_of_nat(v___x_2607_);
v___x_2617_ = ((size_t)1ULL);
v___x_2618_ = lean_usize_sub(v___x_2616_, v___x_2617_);
v___x_2619_ = lean_usize_land(v___x_2615_, v___x_2618_);
v___x_2620_ = lean_array_uget_borrowed(v_buckets_2606_, v___x_2619_);
v___x_2621_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_2605_, v___x_2620_);
return v___x_2621_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg___boxed(lean_object* v_m_2622_, lean_object* v_a_2623_){
_start:
{
uint8_t v_res_2624_; lean_object* v_r_2625_; 
v_res_2624_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_m_2622_, v_a_2623_);
lean_dec(v_a_2623_);
lean_dec_ref(v_m_2622_);
v_r_2625_ = lean_box(v_res_2624_);
return v_r_2625_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(lean_object* v_a_2626_, lean_object* v_x_2627_){
_start:
{
if (!lean_is_scalar(v_x_2627_))
{
lean_object* v_key_2629_; lean_object* v_value_2630_; lean_object* v_tail_2631_; uint8_t v___x_2632_; 
v_key_2629_ = lean_ctor_get(v_x_2627_, 0);
v_value_2630_ = lean_ctor_get(v_x_2627_, 1);
v_tail_2631_ = lean_ctor_get(v_x_2627_, 2);
v___x_2632_ = lean_expr_eqv(v_key_2629_, v_a_2626_);
if (v___x_2632_ == 0)
{
v_x_2627_ = v_tail_2631_;
goto _start;
}
else
{
lean_object* v___x_2634_; 
lean_inc(v_value_2630_);
v___x_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2634_, 0, v_value_2630_);
return v___x_2634_;
}
}
else
{
lean_object* v___x_2628_; 
v___x_2628_ = lean_box(0);
return v___x_2628_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_a_2635_, lean_object* v_x_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(v_a_2635_, v_x_2636_);
lean_dec(v_x_2636_);
lean_dec_ref(v_a_2635_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(lean_object* v_m_2638_, lean_object* v_a_2639_){
_start:
{
lean_object* v_buckets_2640_; lean_object* v___x_2641_; uint64_t v___x_2642_; uint64_t v___x_2643_; uint64_t v___x_2644_; uint64_t v_fold_2645_; uint64_t v___x_2646_; uint64_t v___x_2647_; uint64_t v___x_2648_; size_t v___x_2649_; size_t v___x_2650_; size_t v___x_2651_; size_t v___x_2652_; size_t v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v_buckets_2640_ = lean_ctor_get(v_m_2638_, 1);
v___x_2641_ = lean_array_get_size(v_buckets_2640_);
v___x_2642_ = l_Lean_Expr_hash(v_a_2639_);
v___x_2643_ = 32ULL;
v___x_2644_ = lean_uint64_shift_right(v___x_2642_, v___x_2643_);
v_fold_2645_ = lean_uint64_xor(v___x_2642_, v___x_2644_);
v___x_2646_ = 16ULL;
v___x_2647_ = lean_uint64_shift_right(v_fold_2645_, v___x_2646_);
v___x_2648_ = lean_uint64_xor(v_fold_2645_, v___x_2647_);
v___x_2649_ = lean_uint64_to_usize(v___x_2648_);
v___x_2650_ = lean_usize_of_nat(v___x_2641_);
v___x_2651_ = ((size_t)1ULL);
v___x_2652_ = lean_usize_sub(v___x_2650_, v___x_2651_);
v___x_2653_ = lean_usize_land(v___x_2649_, v___x_2652_);
v___x_2654_ = lean_array_uget_borrowed(v_buckets_2640_, v___x_2653_);
v___x_2655_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(v_a_2639_, v___x_2654_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg___boxed(lean_object* v_m_2656_, lean_object* v_a_2657_){
_start:
{
lean_object* v_res_2658_; 
v_res_2658_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(v_m_2656_, v_a_2657_);
lean_dec_ref(v_a_2657_);
lean_dec_ref(v_m_2656_);
return v_res_2658_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(lean_object* v_a_2659_, lean_object* v_b_2660_, lean_object* v_x_2661_){
_start:
{
if (!lean_is_scalar(v_x_2661_))
{
lean_object* v_key_2662_; lean_object* v_value_2663_; lean_object* v_tail_2664_; lean_object* v___x_2666_; uint8_t v_isShared_2667_; uint8_t v_isSharedCheck_2676_; 
v_key_2662_ = lean_ctor_get(v_x_2661_, 0);
v_value_2663_ = lean_ctor_get(v_x_2661_, 1);
v_tail_2664_ = lean_ctor_get(v_x_2661_, 2);
v_isSharedCheck_2676_ = !lean_is_exclusive(v_x_2661_);
if (v_isSharedCheck_2676_ == 0)
{
v___x_2666_ = v_x_2661_;
v_isShared_2667_ = v_isSharedCheck_2676_;
goto v_resetjp_2665_;
}
else
{
lean_inc(v_tail_2664_);
lean_inc(v_value_2663_);
lean_inc(v_key_2662_);
lean_dec(v_x_2661_);
v___x_2666_ = lean_box(0);
v_isShared_2667_ = v_isSharedCheck_2676_;
goto v_resetjp_2665_;
}
v_resetjp_2665_:
{
uint8_t v___x_2668_; 
v___x_2668_ = lean_expr_eqv(v_key_2662_, v_a_2659_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; lean_object* v___x_2671_; 
v___x_2669_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(v_a_2659_, v_b_2660_, v_tail_2664_);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 2, v___x_2669_);
v___x_2671_ = v___x_2666_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v_key_2662_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_value_2663_);
lean_ctor_set(v_reuseFailAlloc_2672_, 2, v___x_2669_);
v___x_2671_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
return v___x_2671_;
}
}
else
{
lean_object* v___x_2674_; 
lean_dec(v_value_2663_);
lean_dec(v_key_2662_);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 1, v_b_2660_);
lean_ctor_set(v___x_2666_, 0, v_a_2659_);
v___x_2674_ = v___x_2666_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v_a_2659_);
lean_ctor_set(v_reuseFailAlloc_2675_, 1, v_b_2660_);
lean_ctor_set(v_reuseFailAlloc_2675_, 2, v_tail_2664_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
return v___x_2674_;
}
}
}
}
else
{
lean_dec(v_b_2660_);
lean_dec_ref(v_a_2659_);
return v_x_2661_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(lean_object* v_x_2677_, lean_object* v_x_2678_){
_start:
{
if (!lean_is_scalar(v_x_2678_))
{
lean_object* v_key_2679_; lean_object* v_value_2680_; lean_object* v_tail_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2704_; 
v_key_2679_ = lean_ctor_get(v_x_2678_, 0);
v_value_2680_ = lean_ctor_get(v_x_2678_, 1);
v_tail_2681_ = lean_ctor_get(v_x_2678_, 2);
v_isSharedCheck_2704_ = !lean_is_exclusive(v_x_2678_);
if (v_isSharedCheck_2704_ == 0)
{
v___x_2683_ = v_x_2678_;
v_isShared_2684_ = v_isSharedCheck_2704_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_tail_2681_);
lean_inc(v_value_2680_);
lean_inc(v_key_2679_);
lean_dec(v_x_2678_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2704_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2685_; uint64_t v___x_2686_; uint64_t v___x_2687_; uint64_t v___x_2688_; uint64_t v_fold_2689_; uint64_t v___x_2690_; uint64_t v___x_2691_; uint64_t v___x_2692_; size_t v___x_2693_; size_t v___x_2694_; size_t v___x_2695_; size_t v___x_2696_; size_t v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2700_; 
v___x_2685_ = lean_array_get_size(v_x_2677_);
v___x_2686_ = l_Lean_Expr_hash(v_key_2679_);
v___x_2687_ = 32ULL;
v___x_2688_ = lean_uint64_shift_right(v___x_2686_, v___x_2687_);
v_fold_2689_ = lean_uint64_xor(v___x_2686_, v___x_2688_);
v___x_2690_ = 16ULL;
v___x_2691_ = lean_uint64_shift_right(v_fold_2689_, v___x_2690_);
v___x_2692_ = lean_uint64_xor(v_fold_2689_, v___x_2691_);
v___x_2693_ = lean_uint64_to_usize(v___x_2692_);
v___x_2694_ = lean_usize_of_nat(v___x_2685_);
v___x_2695_ = ((size_t)1ULL);
v___x_2696_ = lean_usize_sub(v___x_2694_, v___x_2695_);
v___x_2697_ = lean_usize_land(v___x_2693_, v___x_2696_);
v___x_2698_ = lean_array_uget_borrowed(v_x_2677_, v___x_2697_);
lean_inc(v___x_2698_);
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 2, v___x_2698_);
v___x_2700_ = v___x_2683_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2703_; 
v_reuseFailAlloc_2703_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2703_, 0, v_key_2679_);
lean_ctor_set(v_reuseFailAlloc_2703_, 1, v_value_2680_);
lean_ctor_set(v_reuseFailAlloc_2703_, 2, v___x_2698_);
v___x_2700_ = v_reuseFailAlloc_2703_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_array_uset(v_x_2677_, v___x_2697_, v___x_2700_);
v_x_2677_ = v___x_2701_;
v_x_2678_ = v_tail_2681_;
goto _start;
}
}
}
else
{
return v_x_2677_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(lean_object* v_i_2705_, lean_object* v_source_2706_, lean_object* v_target_2707_){
_start:
{
lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2708_ = lean_array_get_size(v_source_2706_);
v___x_2709_ = lean_nat_dec_lt(v_i_2705_, v___x_2708_);
if (v___x_2709_ == 0)
{
lean_dec_ref(v_source_2706_);
lean_dec(v_i_2705_);
return v_target_2707_;
}
else
{
lean_object* v_xs_2710_; lean_object* v_es_2711_; lean_object* v___x_2712_; lean_object* v_source_2713_; lean_object* v_target_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v_xs_2710_ = lean_ensure_exclusive_array(v_source_2706_);
v_es_2711_ = lean_array_fget_borrowed(v_xs_2710_, v_i_2705_);
v___x_2712_ = lean_box(0);
v_source_2713_ = lean_array_fset_exclusive_no_dec(v_xs_2710_, v_i_2705_, v___x_2712_);
v_target_2714_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(v_target_2707_, v_es_2711_);
v___x_2715_ = lean_unsigned_to_nat(1u);
v___x_2716_ = lean_nat_add(v_i_2705_, v___x_2715_);
lean_dec(v_i_2705_);
v_i_2705_ = v___x_2716_;
v_source_2706_ = v_source_2713_;
v_target_2707_ = v_target_2714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(lean_object* v_data_2718_){
_start:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v_nbuckets_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2719_ = lean_array_get_size(v_data_2718_);
v___x_2720_ = lean_unsigned_to_nat(2u);
v_nbuckets_2721_ = lean_nat_mul(v___x_2719_, v___x_2720_);
v___x_2722_ = lean_unsigned_to_nat(0u);
v___x_2723_ = lean_box(0);
v___x_2724_ = lean_mk_array(v_nbuckets_2721_, v___x_2723_);
v___x_2725_ = lean_array_propagate_mark(v_data_2718_, v___x_2724_);
v___x_2726_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(v___x_2722_, v_data_2718_, v___x_2725_);
return v___x_2726_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(lean_object* v_a_2727_, lean_object* v_x_2728_){
_start:
{
if (!lean_is_scalar(v_x_2728_))
{
lean_object* v_key_2730_; lean_object* v_tail_2731_; uint8_t v___x_2732_; 
v_key_2730_ = lean_ctor_get(v_x_2728_, 0);
v_tail_2731_ = lean_ctor_get(v_x_2728_, 2);
v___x_2732_ = lean_expr_eqv(v_key_2730_, v_a_2727_);
if (v___x_2732_ == 0)
{
v_x_2728_ = v_tail_2731_;
goto _start;
}
else
{
return v___x_2732_;
}
}
else
{
uint8_t v___x_2729_; 
v___x_2729_ = 0;
return v___x_2729_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg___boxed(lean_object* v_a_2734_, lean_object* v_x_2735_){
_start:
{
uint8_t v_res_2736_; lean_object* v_r_2737_; 
v_res_2736_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(v_a_2734_, v_x_2735_);
lean_dec(v_x_2735_);
lean_dec_ref(v_a_2734_);
v_r_2737_ = lean_box(v_res_2736_);
return v_r_2737_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(lean_object* v_m_2738_, lean_object* v_a_2739_, lean_object* v_b_2740_){
_start:
{
lean_object* v_size_2741_; lean_object* v_buckets_2742_; lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2785_; 
v_size_2741_ = lean_ctor_get(v_m_2738_, 0);
v_buckets_2742_ = lean_ctor_get(v_m_2738_, 1);
v_isSharedCheck_2785_ = !lean_is_exclusive(v_m_2738_);
if (v_isSharedCheck_2785_ == 0)
{
v___x_2744_ = v_m_2738_;
v_isShared_2745_ = v_isSharedCheck_2785_;
goto v_resetjp_2743_;
}
else
{
lean_inc(v_buckets_2742_);
lean_inc(v_size_2741_);
lean_dec(v_m_2738_);
v___x_2744_ = lean_box(0);
v_isShared_2745_ = v_isSharedCheck_2785_;
goto v_resetjp_2743_;
}
v_resetjp_2743_:
{
lean_object* v___x_2746_; uint64_t v___x_2747_; uint64_t v___x_2748_; uint64_t v___x_2749_; uint64_t v_fold_2750_; uint64_t v___x_2751_; uint64_t v___x_2752_; uint64_t v___x_2753_; size_t v___x_2754_; size_t v___x_2755_; size_t v___x_2756_; size_t v___x_2757_; size_t v___x_2758_; lean_object* v_bkt_2759_; uint8_t v___x_2760_; 
v___x_2746_ = lean_array_get_size(v_buckets_2742_);
v___x_2747_ = l_Lean_Expr_hash(v_a_2739_);
v___x_2748_ = 32ULL;
v___x_2749_ = lean_uint64_shift_right(v___x_2747_, v___x_2748_);
v_fold_2750_ = lean_uint64_xor(v___x_2747_, v___x_2749_);
v___x_2751_ = 16ULL;
v___x_2752_ = lean_uint64_shift_right(v_fold_2750_, v___x_2751_);
v___x_2753_ = lean_uint64_xor(v_fold_2750_, v___x_2752_);
v___x_2754_ = lean_uint64_to_usize(v___x_2753_);
v___x_2755_ = lean_usize_of_nat(v___x_2746_);
v___x_2756_ = ((size_t)1ULL);
v___x_2757_ = lean_usize_sub(v___x_2755_, v___x_2756_);
v___x_2758_ = lean_usize_land(v___x_2754_, v___x_2757_);
v_bkt_2759_ = lean_array_uget_borrowed(v_buckets_2742_, v___x_2758_);
v___x_2760_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(v_a_2739_, v_bkt_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; lean_object* v_size_x27_2762_; lean_object* v___x_2763_; lean_object* v_buckets_x27_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2761_ = lean_unsigned_to_nat(1u);
v_size_x27_2762_ = lean_nat_add(v_size_2741_, v___x_2761_);
lean_dec(v_size_2741_);
lean_inc(v_bkt_2759_);
v___x_2763_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2763_, 0, v_a_2739_);
lean_ctor_set(v___x_2763_, 1, v_b_2740_);
lean_ctor_set(v___x_2763_, 2, v_bkt_2759_);
v_buckets_x27_2764_ = lean_array_uset(v_buckets_2742_, v___x_2758_, v___x_2763_);
v___x_2765_ = lean_unsigned_to_nat(4u);
v___x_2766_ = lean_nat_mul(v_size_x27_2762_, v___x_2765_);
v___x_2767_ = lean_unsigned_to_nat(3u);
v___x_2768_ = lean_nat_div(v___x_2766_, v___x_2767_);
lean_dec(v___x_2766_);
v___x_2769_ = lean_array_get_size(v_buckets_x27_2764_);
v___x_2770_ = lean_nat_dec_le(v___x_2768_, v___x_2769_);
lean_dec(v___x_2768_);
if (v___x_2770_ == 0)
{
lean_object* v_val_2771_; lean_object* v___x_2773_; 
v_val_2771_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(v_buckets_x27_2764_);
if (v_isShared_2745_ == 0)
{
lean_ctor_set(v___x_2744_, 1, v_val_2771_);
lean_ctor_set(v___x_2744_, 0, v_size_x27_2762_);
v___x_2773_ = v___x_2744_;
goto v_reusejp_2772_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v_size_x27_2762_);
lean_ctor_set(v_reuseFailAlloc_2774_, 1, v_val_2771_);
v___x_2773_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2772_;
}
v_reusejp_2772_:
{
return v___x_2773_;
}
}
else
{
lean_object* v___x_2776_; 
if (v_isShared_2745_ == 0)
{
lean_ctor_set(v___x_2744_, 1, v_buckets_x27_2764_);
lean_ctor_set(v___x_2744_, 0, v_size_x27_2762_);
v___x_2776_ = v___x_2744_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v_size_x27_2762_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v_buckets_x27_2764_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
}
else
{
lean_object* v___x_2778_; lean_object* v_buckets_x27_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2783_; 
lean_inc(v_bkt_2759_);
v___x_2778_ = lean_box(0);
v_buckets_x27_2779_ = lean_array_uset(v_buckets_2742_, v___x_2758_, v___x_2778_);
v___x_2780_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(v_a_2739_, v_b_2740_, v_bkt_2759_);
v___x_2781_ = lean_array_uset(v_buckets_x27_2779_, v___x_2758_, v___x_2780_);
if (v_isShared_2745_ == 0)
{
lean_ctor_set(v___x_2744_, 1, v___x_2781_);
v___x_2783_ = v___x_2744_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v_size_2741_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v___x_2781_);
v___x_2783_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
return v___x_2783_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(lean_object* v_g_2786_, lean_object* v_e_2787_, lean_object* v_a_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v_a_2794_; lean_object* v_fst_2795_; lean_object* v___y_2801_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2804_ = lean_st_ref_get(v_a_2788_);
v___x_2805_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(v___x_2804_, v_e_2787_);
lean_dec(v___x_2804_);
if (!lean_is_scalar(v___x_2805_))
{
lean_object* v_val_2857_; lean_object* v___x_2858_; uint8_t v_tag_2859_; 
lean_dec_ref(v_e_2787_);
lean_dec_ref(v_g_2786_);
v_val_2857_ = lean_ctor_get(v___x_2805_, 0);
lean_inc(v_val_2857_);
lean_dec_ref_known(v___x_2805_, 1);
v___x_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2858_, 0, v_val_2857_);
lean_ctor_set(v___x_2858_, 1, v___y_2789_);
v_tag_2859_ = 0;
struct lean_results_1 _res = {v___x_2858_, v_tag_2859_};
return _res;
}
else
{
lean_object* v___x_2806_; 
lean_inc_ref(v_g_2786_);
lean_inc(v___y_2791_);
lean_inc_ref(v___y_2790_);
lean_inc_ref(v_e_2787_);
v___x_2806_ = lean_apply_5(v_g_2786_, v_e_2787_, v___y_2789_, v___y_2790_, v___y_2791_, lean_box(0));
if (lean_ptr_tag(v___x_2806_) == 0)
{
lean_object* v_a_2807_; lean_object* v_fst_2808_; lean_object* v_snd_2809_; lean_object* v___x_2811_; uint8_t v_isShared_2812_; uint8_t v_isSharedCheck_2854_; 
v_a_2807_ = lean_ctor_get(v___x_2806_, 0);
lean_inc(v_a_2807_);
lean_dec_ref_known(v___x_2806_, 1);
v_fst_2808_ = lean_ctor_get(v_a_2807_, 0);
v_snd_2809_ = lean_ctor_get(v_a_2807_, 1);
v_isSharedCheck_2854_ = !lean_is_exclusive(v_a_2807_);
if (v_isSharedCheck_2854_ == 0)
{
v___x_2811_ = v_a_2807_;
v_isShared_2812_ = v_isSharedCheck_2854_;
goto v_resetjp_2810_;
}
else
{
lean_inc(v_snd_2809_);
lean_inc(v_fst_2808_);
lean_dec(v_a_2807_);
v___x_2811_ = lean_box(0);
v_isShared_2812_ = v_isSharedCheck_2854_;
goto v_resetjp_2810_;
}
v_resetjp_2810_:
{
lean_object* v_d_2814_; lean_object* v_b_2815_; lean_object* v___y_2816_; uint8_t v___x_2821_; 
v___x_2821_ = lean_unbox(v_fst_2808_);
lean_dec(v_fst_2808_);
if (v___x_2821_ == 0)
{
lean_object* v___x_2822_; lean_object* v___x_2824_; 
lean_dec_ref(v_g_2786_);
v___x_2822_ = lean_box(0);
if (v_isShared_2812_ == 0)
{
lean_ctor_set(v___x_2811_, 0, v___x_2822_);
v___x_2824_ = v___x_2811_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2825_; 
v_reuseFailAlloc_2825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2825_, 0, v___x_2822_);
lean_ctor_set(v_reuseFailAlloc_2825_, 1, v_snd_2809_);
v___x_2824_ = v_reuseFailAlloc_2825_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
v_a_2794_ = v___x_2824_;
v_fst_2795_ = v___x_2822_;
goto v___jp_2793_;
}
}
else
{
switch(lean_ptr_tag(v_e_2787_))
{
case 7:
{
lean_object* v_binderType_2826_; lean_object* v_body_2827_; 
lean_del_object(v___x_2811_);
v_binderType_2826_ = lean_ctor_get(v_e_2787_, 1);
v_body_2827_ = lean_ctor_get(v_e_2787_, 2);
lean_inc_ref(v_body_2827_);
lean_inc_ref(v_binderType_2826_);
v_d_2814_ = v_binderType_2826_;
v_b_2815_ = v_body_2827_;
v___y_2816_ = v_a_2788_;
goto v___jp_2813_;
}
case 6:
{
lean_object* v_binderType_2828_; lean_object* v_body_2829_; 
lean_del_object(v___x_2811_);
v_binderType_2828_ = lean_ctor_get(v_e_2787_, 1);
v_body_2829_ = lean_ctor_get(v_e_2787_, 2);
lean_inc_ref(v_body_2829_);
lean_inc_ref(v_binderType_2828_);
v_d_2814_ = v_binderType_2828_;
v_b_2815_ = v_body_2829_;
v___y_2816_ = v_a_2788_;
goto v___jp_2813_;
}
case 8:
{
lean_object* v_type_2830_; lean_object* v_value_2831_; lean_object* v_body_2832_; lean_object* v___y_2833_; uint8_t v___y_2834_; 
lean_del_object(v___x_2811_);
v_type_2830_ = lean_ctor_get(v_e_2787_, 1);
v_value_2831_ = lean_ctor_get(v_e_2787_, 2);
v_body_2832_ = lean_ctor_get(v_e_2787_, 3);
lean_inc_ref(v_type_2830_);
lean_inc_ref(v_g_2786_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_type_2830_, v_a_2788_, v_snd_2809_, v___y_2790_, v___y_2791_);
v___y_2833_ = _res.v0;
v___y_2834_ = _res.v1;
}
if (v___y_2834_ == 0)
{
lean_object* v_snd_2835_; lean_object* v___y_2836_; uint8_t v___y_2837_; 
v_snd_2835_ = lean_ctor_get(v___y_2833_, 1);
lean_inc(v_snd_2835_);
lean_dec(v___y_2833_);
lean_inc_ref(v_value_2831_);
lean_inc_ref(v_g_2786_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_value_2831_, v_a_2788_, v_snd_2835_, v___y_2790_, v___y_2791_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
if (v___y_2837_ == 0)
{
lean_object* v_snd_2838_; lean_object* v___x_2839_; 
v_snd_2838_ = lean_ctor_get(v___y_2836_, 1);
lean_inc(v_snd_2838_);
lean_dec(v___y_2836_);
lean_inc_ref(v_body_2832_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_body_2832_, v_a_2788_, v_snd_2838_, v___y_2790_, v___y_2791_);
v___x_2839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2839_, 0, _res.v0);
}
v___y_2801_ = v___x_2839_;
goto v___jp_2800_;
}
else
{
lean_dec_ref_known(v_e_2787_, 4);
lean_dec_ref(v_g_2786_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2787_, 4);
lean_dec_ref(v_g_2786_);
struct lean_results_1 _res = {v___y_2833_, v___y_2834_};
return _res;
}
}
case 5:
{
lean_object* v_fn_2840_; lean_object* v_arg_2841_; lean_object* v___y_2842_; uint8_t v___y_2843_; 
lean_del_object(v___x_2811_);
v_fn_2840_ = lean_ctor_get(v_e_2787_, 0);
v_arg_2841_ = lean_ctor_get(v_e_2787_, 1);
lean_inc_ref(v_fn_2840_);
lean_inc_ref(v_g_2786_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_fn_2840_, v_a_2788_, v_snd_2809_, v___y_2790_, v___y_2791_);
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
lean_object* v_snd_2844_; lean_object* v___x_2845_; 
v_snd_2844_ = lean_ctor_get(v___y_2842_, 1);
lean_inc(v_snd_2844_);
lean_dec(v___y_2842_);
lean_inc_ref(v_arg_2841_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_arg_2841_, v_a_2788_, v_snd_2844_, v___y_2790_, v___y_2791_);
v___x_2845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2845_, 0, _res.v0);
}
v___y_2801_ = v___x_2845_;
goto v___jp_2800_;
}
else
{
lean_dec_ref_known(v_e_2787_, 2);
lean_dec_ref(v_g_2786_);
struct lean_results_1 _res = {v___y_2842_, v___y_2843_};
return _res;
}
}
case 10:
{
lean_object* v_expr_2846_; lean_object* v___x_2847_; 
lean_del_object(v___x_2811_);
v_expr_2846_ = lean_ctor_get(v_e_2787_, 1);
lean_inc_ref(v_expr_2846_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_expr_2846_, v_a_2788_, v_snd_2809_, v___y_2790_, v___y_2791_);
v___x_2847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2847_, 0, _res.v0);
}
v___y_2801_ = v___x_2847_;
goto v___jp_2800_;
}
case 11:
{
lean_object* v_struct_2848_; lean_object* v___x_2849_; 
lean_del_object(v___x_2811_);
v_struct_2848_ = lean_ctor_get(v_e_2787_, 2);
lean_inc_ref(v_struct_2848_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_struct_2848_, v_a_2788_, v_snd_2809_, v___y_2790_, v___y_2791_);
v___x_2849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2849_, 0, _res.v0);
}
v___y_2801_ = v___x_2849_;
goto v___jp_2800_;
}
default: 
{
lean_object* v___x_2850_; lean_object* v___x_2852_; 
lean_dec_ref(v_g_2786_);
v___x_2850_ = lean_box(0);
if (v_isShared_2812_ == 0)
{
lean_ctor_set(v___x_2811_, 0, v___x_2850_);
v___x_2852_ = v___x_2811_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2853_, 1, v_snd_2809_);
v___x_2852_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
v_a_2794_ = v___x_2852_;
v_fst_2795_ = v___x_2850_;
goto v___jp_2793_;
}
}
}
}
v___jp_2813_:
{
lean_object* v___y_2817_; uint8_t v___y_2818_; 
lean_inc_ref(v_g_2786_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_d_2814_, v___y_2816_, v_snd_2809_, v___y_2790_, v___y_2791_);
v___y_2817_ = _res.v0;
v___y_2818_ = _res.v1;
}
if (v___y_2818_ == 0)
{
lean_object* v_snd_2819_; lean_object* v___x_2820_; 
v_snd_2819_ = lean_ctor_get(v___y_2817_, 1);
lean_inc(v_snd_2819_);
lean_dec(v___y_2817_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2786_, v_b_2815_, v___y_2816_, v_snd_2819_, v___y_2790_, v___y_2791_);
v___x_2820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2820_, 0, _res.v0);
}
v___y_2801_ = v___x_2820_;
goto v___jp_2800_;
}
else
{
lean_dec_ref(v_b_2815_);
lean_dec_ref(v_e_2787_);
lean_dec_ref(v_g_2786_);
struct lean_results_1 _res = {v___y_2817_, v___y_2818_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2855_; uint8_t v_tag_2856_; 
lean_dec_ref(v_e_2787_);
lean_dec_ref(v_g_2786_);
v_a_2855_ = lean_ctor_get(v___x_2806_, 0);
lean_inc(v_a_2855_);
lean_dec_ref_known(v___x_2806_, 1);
v_tag_2856_ = 1;
struct lean_results_1 _res = {v_a_2855_, v_tag_2856_};
return _res;
}
}
v___jp_2793_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; uint8_t v_tag_2799_; 
v___x_2796_ = lean_st_ref_take(v_a_2788_);
v___x_2797_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(v___x_2796_, v_e_2787_, v_fst_2795_);
v___x_2798_ = lean_st_ref_put(v_a_2788_, v___x_2797_);
v_tag_2799_ = 0;
struct lean_results_1 _res = {v_a_2794_, v_tag_2799_};
return _res;
}
v___jp_2800_:
{
if (lean_ptr_tag(v___y_2801_) == 0)
{
lean_object* v_a_2802_; lean_object* v_fst_2803_; 
v_a_2802_ = lean_ctor_get(v___y_2801_, 0);
lean_inc(v_a_2802_);
lean_dec_ref_known(v___y_2801_, 1);
v_fst_2803_ = lean_ctor_get(v_a_2802_, 0);
lean_inc(v_fst_2803_);
v_a_2794_ = v_a_2802_;
v_fst_2795_ = v_fst_2803_;
goto v___jp_2793_;
}
else
{
lean_dec_ref(v_e_2787_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2801_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2801_);
lean_dec_ref(v___y_2801_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3___boxed(lean_object* v_g_2860_, lean_object* v_e_2861_, lean_object* v_a_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_){
_start:
{
lean_object* v_res_2867_; 
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_2860_, v_e_2861_, v_a_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
v_res_2867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2867_, 0, _res.v0);
}
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
lean_dec(v_a_2862_);
return v_res_2867_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0(void){
_start:
{
lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2868_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2869_, 0, v___x_2868_);
return v___x_2869_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1(void){
_start:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2870_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0);
v___x_2871_ = lean_unsigned_to_nat(0u);
v___x_2872_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2872_, 0, v___x_2871_);
lean_ctor_set(v___x_2872_, 1, v___x_2871_);
lean_ctor_set(v___x_2872_, 2, v___x_2871_);
lean_ctor_set(v___x_2872_, 3, v___x_2871_);
lean_ctor_set(v___x_2872_, 4, v___x_2870_);
lean_ctor_set(v___x_2872_, 5, v___x_2870_);
lean_ctor_set(v___x_2872_, 6, v___x_2870_);
lean_ctor_set(v___x_2872_, 7, v___x_2870_);
lean_ctor_set(v___x_2872_, 8, v___x_2870_);
lean_ctor_set(v___x_2872_, 9, v___x_2870_);
lean_ctor_set(v___x_2872_, 10, v___x_2870_);
return v___x_2872_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2(void){
_start:
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2873_ = lean_unsigned_to_nat(32u);
v___x_2874_ = lean_mk_empty_array_with_capacity(v___x_2873_);
v___x_2875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2874_);
return v___x_2875_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3(void){
_start:
{
size_t v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2876_ = ((size_t)5ULL);
v___x_2877_ = lean_unsigned_to_nat(0u);
v___x_2878_ = lean_unsigned_to_nat(32u);
v___x_2879_ = lean_mk_empty_array_with_capacity(v___x_2878_);
v___x_2880_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2);
v___x_2881_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2881_, 0, v___x_2880_);
lean_ctor_set(v___x_2881_, 1, v___x_2879_);
lean_ctor_set(v___x_2881_, 2, v___x_2877_);
lean_ctor_set(v___x_2881_, 3, v___x_2877_);
lean_ctor_set_usize(v___x_2881_, 4, v___x_2876_);
return v___x_2881_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4(void){
_start:
{
lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; 
v___x_2882_ = lean_box(1);
v___x_2883_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3);
v___x_2884_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0);
v___x_2885_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2884_);
lean_ctor_set(v___x_2885_, 1, v___x_2883_);
lean_ctor_set(v___x_2885_, 2, v___x_2882_);
return v___x_2885_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(lean_object* v_msgData_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_){
_start:
{
lean_object* v___x_2890_; lean_object* v_toCold_2891_; lean_object* v_env_2892_; lean_object* v_options_2893_; uint8_t v___x_2894_; lean_object* v_env_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v_tag_2900_; 
v___x_2890_ = lean_st_ref_get(v___y_2888_);
v_toCold_2891_ = lean_ctor_get(v___y_2887_, 0);
v_env_2892_ = lean_ctor_get(v___x_2890_, 0);
lean_inc_ref(v_env_2892_);
lean_dec(v___x_2890_);
v_options_2893_ = lean_ctor_get(v_toCold_2891_, 2);
v___x_2894_ = 0;
v_env_2895_ = l_Lean_Environment_setRecordingDeps(v_env_2892_, v___x_2894_);
v___x_2896_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1);
v___x_2897_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4);
lean_inc_ref(v_options_2893_);
v___x_2898_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2898_, 0, v_env_2895_);
lean_ctor_set(v___x_2898_, 1, v___x_2896_);
lean_ctor_set(v___x_2898_, 2, v___x_2897_);
lean_ctor_set(v___x_2898_, 3, v_options_2893_);
v___x_2899_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2899_, 0, v___x_2898_);
lean_ctor_set(v___x_2899_, 1, v_msgData_2886_);
v_tag_2900_ = 0;
struct lean_results_1 _res = {v___x_2899_, v_tag_2900_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___boxed(lean_object* v_msgData_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_){
_start:
{
lean_object* v_res_2905_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msgData_2901_, v___y_2902_, v___y_2903_);
v_res_2905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2905_, 0, _res.v0);
}
lean_dec(v___y_2903_);
lean_dec_ref(v___y_2902_);
return v_res_2905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(lean_object* v_msg_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_){
_start:
{
lean_object* v_ref_2910_; lean_object* v___y_2911_; uint8_t v___y_2912_; lean_object* v___x_2913_; uint8_t v_tag_2914_; 
v_ref_2910_ = lean_ctor_get(v___y_2907_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msg_2906_, v___y_2907_, v___y_2908_);
v___y_2911_ = _res.v0;
v___y_2912_ = _res.v1;
}
lean_inc(v_ref_2910_);
v___x_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2913_, 0, v_ref_2910_);
lean_ctor_set(v___x_2913_, 1, v___y_2911_);
v_tag_2914_ = 1;
struct lean_results_1 _res = {v___x_2913_, v_tag_2914_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg___boxed(lean_object* v_msg_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_){
_start:
{
lean_object* v_res_2919_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(v_msg_2915_, v___y_2916_, v___y_2917_);
v_res_2919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2919_, 0, _res.v0);
}
lean_dec(v___y_2917_);
lean_dec_ref(v___y_2916_);
return v_res_2919_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(lean_object* v_cls_2923_, lean_object* v_msg_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_){
_start:
{
lean_object* v_ref_2929_; lean_object* v___y_2930_; uint8_t v___y_2931_; lean_object* v___x_2932_; lean_object* v_traceState_2933_; lean_object* v_env_2934_; lean_object* v_nextMacroScope_2935_; lean_object* v_ngen_2936_; lean_object* v_auxDeclNGen_2937_; lean_object* v_cache_2938_; lean_object* v_recordedDeps_2939_; lean_object* v_messages_2940_; lean_object* v_infoState_2941_; lean_object* v_snapshotTasks_2942_; lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_2971_; 
v_ref_2929_ = lean_ctor_get(v___y_2926_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msg_2924_, v___y_2926_, v___y_2927_);
v___y_2930_ = _res.v0;
v___y_2931_ = _res.v1;
}
v___x_2932_ = lean_st_ref_take(v___y_2927_);
v_traceState_2933_ = lean_ctor_get(v___x_2932_, 4);
v_env_2934_ = lean_ctor_get(v___x_2932_, 0);
v_nextMacroScope_2935_ = lean_ctor_get(v___x_2932_, 1);
v_ngen_2936_ = lean_ctor_get(v___x_2932_, 2);
v_auxDeclNGen_2937_ = lean_ctor_get(v___x_2932_, 3);
v_cache_2938_ = lean_ctor_get(v___x_2932_, 5);
v_recordedDeps_2939_ = lean_ctor_get(v___x_2932_, 6);
v_messages_2940_ = lean_ctor_get(v___x_2932_, 7);
v_infoState_2941_ = lean_ctor_get(v___x_2932_, 8);
v_snapshotTasks_2942_ = lean_ctor_get(v___x_2932_, 9);
v_isSharedCheck_2971_ = !lean_is_exclusive(v___x_2932_);
if (v_isSharedCheck_2971_ == 0)
{
v___x_2944_ = v___x_2932_;
v_isShared_2945_ = v_isSharedCheck_2971_;
goto v_resetjp_2943_;
}
else
{
lean_inc(v_snapshotTasks_2942_);
lean_inc(v_infoState_2941_);
lean_inc(v_messages_2940_);
lean_inc(v_recordedDeps_2939_);
lean_inc(v_cache_2938_);
lean_inc(v_traceState_2933_);
lean_inc(v_auxDeclNGen_2937_);
lean_inc(v_ngen_2936_);
lean_inc(v_nextMacroScope_2935_);
lean_inc(v_env_2934_);
lean_dec(v___x_2932_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_2971_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
uint64_t v_tid_2946_; lean_object* v_traces_2947_; lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2970_; 
v_tid_2946_ = lean_ctor_get_uint64(v_traceState_2933_, sizeof(void*)*1);
v_traces_2947_ = lean_ctor_get(v_traceState_2933_, 0);
v_isSharedCheck_2970_ = !lean_is_exclusive(v_traceState_2933_);
if (v_isSharedCheck_2970_ == 0)
{
v___x_2949_ = v_traceState_2933_;
v_isShared_2950_ = v_isSharedCheck_2970_;
goto v_resetjp_2948_;
}
else
{
lean_inc(v_traces_2947_);
lean_dec(v_traceState_2933_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2970_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; double v___x_2953_; uint8_t v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2962_; 
v___x_2951_ = lean_box(0);
v___x_2952_ = lean_box(0);
v___x_2953_ = lean_float_of_bits(0ULL);
v___x_2954_ = 0;
v___x_2955_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0));
v___x_2956_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2956_, 0, v_cls_2923_);
lean_ctor_set(v___x_2956_, 1, v___x_2952_);
lean_ctor_set(v___x_2956_, 2, v___x_2955_);
lean_ctor_set_float(v___x_2956_, sizeof(void*)*3, v___x_2953_);
lean_ctor_set_float(v___x_2956_, sizeof(void*)*3 + 8, v___x_2953_);
lean_ctor_set_uint8(v___x_2956_, sizeof(void*)*3 + 16, v___x_2954_);
v___x_2957_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1));
v___x_2958_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2956_);
lean_ctor_set(v___x_2958_, 1, v___y_2930_);
lean_ctor_set(v___x_2958_, 2, v___x_2957_);
lean_inc(v_ref_2929_);
v___x_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2959_, 0, v_ref_2929_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
v___x_2960_ = l_Lean_PersistentArray_push___redArg(v_traces_2947_, v___x_2959_);
if (v_isShared_2950_ == 0)
{
lean_ctor_set(v___x_2949_, 0, v___x_2960_);
v___x_2962_ = v___x_2949_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v___x_2960_);
lean_ctor_set_uint64(v_reuseFailAlloc_2969_, sizeof(void*)*1, v_tid_2946_);
v___x_2962_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
lean_object* v___x_2964_; 
if (v_isShared_2945_ == 0)
{
lean_ctor_set(v___x_2944_, 4, v___x_2962_);
v___x_2964_ = v___x_2944_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_env_2934_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v_nextMacroScope_2935_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v_ngen_2936_);
lean_ctor_set(v_reuseFailAlloc_2968_, 3, v_auxDeclNGen_2937_);
lean_ctor_set(v_reuseFailAlloc_2968_, 4, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2968_, 5, v_cache_2938_);
lean_ctor_set(v_reuseFailAlloc_2968_, 6, v_recordedDeps_2939_);
lean_ctor_set(v_reuseFailAlloc_2968_, 7, v_messages_2940_);
lean_ctor_set(v_reuseFailAlloc_2968_, 8, v_infoState_2941_);
lean_ctor_set(v_reuseFailAlloc_2968_, 9, v_snapshotTasks_2942_);
v___x_2964_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
lean_object* v___x_2965_; lean_object* v___x_2966_; uint8_t v_tag_2967_; 
v___x_2965_ = lean_st_ref_put(v___y_2927_, v___x_2964_);
v___x_2966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2951_);
lean_ctor_set(v___x_2966_, 1, v___y_2925_);
v_tag_2967_ = 0;
struct lean_results_1 _res = {v___x_2966_, v_tag_2967_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___boxed(lean_object* v_cls_2972_, lean_object* v_msg_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_){
_start:
{
lean_object* v_res_2978_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(v_cls_2972_, v_msg_2973_, v___y_2974_, v___y_2975_, v___y_2976_);
v_res_2978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2978_, 0, _res.v0);
}
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
return v_res_2978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(lean_object* v_a_2979_, lean_object* v_x_2980_){
_start:
{
if (!lean_is_scalar(v_x_2980_))
{
lean_object* v_key_2982_; lean_object* v_value_2983_; lean_object* v_tail_2984_; uint8_t v___x_2985_; 
v_key_2982_ = lean_ctor_get(v_x_2980_, 0);
v_value_2983_ = lean_ctor_get(v_x_2980_, 1);
v_tail_2984_ = lean_ctor_get(v_x_2980_, 2);
v___x_2985_ = l_Lean_instBEqFVarId_beq(v_key_2982_, v_a_2979_);
if (v___x_2985_ == 0)
{
v_x_2980_ = v_tail_2984_;
goto _start;
}
else
{
lean_object* v___x_2987_; 
lean_inc(v_value_2983_);
v___x_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2987_, 0, v_value_2983_);
return v___x_2987_;
}
}
else
{
lean_object* v___x_2981_; 
v___x_2981_ = lean_box(0);
return v___x_2981_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_2988_, lean_object* v_x_2989_){
_start:
{
lean_object* v_res_2990_; 
v_res_2990_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(v_a_2988_, v_x_2989_);
lean_dec(v_x_2989_);
lean_dec(v_a_2988_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(lean_object* v_m_2991_, lean_object* v_a_2992_){
_start:
{
lean_object* v_buckets_2993_; lean_object* v___x_2994_; uint64_t v___x_2995_; uint64_t v___x_2996_; uint64_t v___x_2997_; uint64_t v_fold_2998_; uint64_t v___x_2999_; uint64_t v___x_3000_; uint64_t v___x_3001_; size_t v___x_3002_; size_t v___x_3003_; size_t v___x_3004_; size_t v___x_3005_; size_t v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
v_buckets_2993_ = lean_ctor_get(v_m_2991_, 1);
v___x_2994_ = lean_array_get_size(v_buckets_2993_);
v___x_2995_ = l_Lean_instHashableFVarId_hash(v_a_2992_);
v___x_2996_ = 32ULL;
v___x_2997_ = lean_uint64_shift_right(v___x_2995_, v___x_2996_);
v_fold_2998_ = lean_uint64_xor(v___x_2995_, v___x_2997_);
v___x_2999_ = 16ULL;
v___x_3000_ = lean_uint64_shift_right(v_fold_2998_, v___x_2999_);
v___x_3001_ = lean_uint64_xor(v_fold_2998_, v___x_3000_);
v___x_3002_ = lean_uint64_to_usize(v___x_3001_);
v___x_3003_ = lean_usize_of_nat(v___x_2994_);
v___x_3004_ = ((size_t)1ULL);
v___x_3005_ = lean_usize_sub(v___x_3003_, v___x_3004_);
v___x_3006_ = lean_usize_land(v___x_3002_, v___x_3005_);
v___x_3007_ = lean_array_uget_borrowed(v_buckets_2993_, v___x_3006_);
v___x_3008_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(v_a_2992_, v___x_3007_);
return v___x_3008_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg___boxed(lean_object* v_m_3009_, lean_object* v_a_3010_){
_start:
{
lean_object* v_res_3011_; 
v_res_3011_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(v_m_3009_, v_a_3010_);
lean_dec(v_a_3010_);
lean_dec_ref(v_m_3009_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0___boxed(lean_object* v___x_3012_, lean_object* v_m_3013_, lean_object* v_e_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_){
_start:
{
uint8_t v___x_13468__boxed_3019_; lean_object* v_res_3020_; 
v___x_13468__boxed_3019_ = lean_unbox(v___x_3012_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0(v___x_13468__boxed_3019_, v_m_3013_, v_e_3014_, v___y_3015_, v___y_3016_, v___y_3017_);
v_res_3020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3020_, 0, _res.v0);
}
lean_dec(v___y_3017_);
lean_dec_ref(v___y_3016_);
lean_dec_ref(v_e_3014_);
return v_res_3020_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0(void){
_start:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; 
v___x_3021_ = lean_box(0);
v___x_3022_ = lean_unsigned_to_nat(16u);
v___x_3023_ = lean_mk_array(v___x_3022_, v___x_3021_);
return v___x_3023_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1(void){
_start:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
v___x_3024_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0);
v___x_3025_ = lean_unsigned_to_nat(0u);
v___x_3026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3026_, 0, v___x_3025_);
lean_ctor_set(v___x_3026_, 1, v___x_3024_);
return v___x_3026_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5(void){
_start:
{
lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3030_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__4));
v___x_3031_ = lean_unsigned_to_nat(4u);
v___x_3032_ = lean_unsigned_to_nat(390u);
v___x_3033_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__3));
v___x_3034_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3035_ = l_mkPanicMessageWithDecl(v___x_3034_, v___x_3033_, v___x_3032_, v___x_3031_, v___x_3030_);
return v___x_3035_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7(void){
_start:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3037_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__6));
v___x_3038_ = l_Lean_stringToMessageData(v___x_3037_);
return v___x_3038_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13(void){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
v___x_3048_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12));
v___x_3049_ = l_Lean_Name_append(v___x_3048_, v___x_3047_);
return v___x_3049_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15(void){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3051_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__14));
v___x_3052_ = l_Lean_stringToMessageData(v___x_3051_);
return v___x_3052_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17(void){
_start:
{
lean_object* v___x_3054_; lean_object* v___x_3055_; 
v___x_3054_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__16));
v___x_3055_ = l_Lean_stringToMessageData(v___x_3054_);
return v___x_3055_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(lean_object* v_m_3056_, lean_object* v_fvarId_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_){
_start:
{
lean_object* v___x_3062_; 
v___x_3062_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(v_m_3056_, v_fvarId_3057_);
if (lean_obj_tag(v___x_3062_) == 1)
{
lean_object* v_val_3063_; lean_object* v_fst_3064_; lean_object* v_snd_3065_; lean_object* v___x_3067_; uint8_t v_isShared_3068_; uint8_t v_isSharedCheck_3162_; 
v_val_3063_ = lean_ctor_get(v___x_3062_, 0);
lean_inc(v_val_3063_);
lean_dec_ref_known(v___x_3062_, 1);
v_fst_3064_ = lean_ctor_get(v_val_3063_, 0);
v_snd_3065_ = lean_ctor_get(v_val_3063_, 1);
v_isSharedCheck_3162_ = !lean_is_exclusive(v_val_3063_);
if (v_isSharedCheck_3162_ == 0)
{
v___x_3067_ = v_val_3063_;
v_isShared_3068_ = v_isSharedCheck_3162_;
goto v_resetjp_3066_;
}
else
{
lean_inc(v_snd_3065_);
lean_inc(v_fst_3064_);
lean_dec(v_val_3063_);
v___x_3067_ = lean_box(0);
v_isShared_3068_ = v_isSharedCheck_3162_;
goto v_resetjp_3066_;
}
v_resetjp_3066_:
{
lean_object* v_tempMark_3069_; lean_object* v_doneMark_3070_; lean_object* v___x_3071_; uint8_t v___x_3072_; 
v_tempMark_3069_ = lean_ctor_get(v_a_3058_, 0);
v_doneMark_3070_ = lean_ctor_get(v_a_3058_, 1);
v___x_3071_ = l_Lean_LocalDecl_fvarId(v_fst_3064_);
v___x_3072_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_doneMark_3070_, v___x_3071_);
if (v___x_3072_ == 0)
{
lean_object* v_toCold_3073_; lean_object* v_options_3074_; lean_object* v_inheritedTraceOptions_3075_; uint8_t v_hasTrace_3076_; uint8_t v___x_3077_; lean_object* v___x_3078_; lean_object* v___f_3079_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3132_; lean_object* v_tempMark_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; 
lean_del_object(v___x_3067_);
v_toCold_3073_ = lean_ctor_get(v_a_3059_, 0);
v_options_3074_ = lean_ctor_get(v_toCold_3073_, 2);
v_inheritedTraceOptions_3075_ = lean_ctor_get(v_toCold_3073_, 11);
v_hasTrace_3076_ = lean_ctor_get_uint8(v_options_3074_, sizeof(void*)*1);
v___x_3077_ = 1;
v___x_3078_ = lean_box(v___x_3077_);
v___f_3079_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3079_, 0, v___x_3078_);
lean_closure_set(v___f_3079_, 1, v_m_3056_);
if (v_hasTrace_3076_ == 0)
{
lean_inc_ref(v_tempMark_3069_);
v___y_3132_ = v_a_3058_;
v_tempMark_3133_ = v_tempMark_3069_;
v___y_3134_ = v_a_3059_;
v___y_3135_ = v_a_3060_;
goto v___jp_3131_;
}
else
{
lean_object* v___x_3141_; lean_object* v___x_3142_; uint8_t v___x_3143_; 
v___x_3141_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
v___x_3142_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13);
v___x_3143_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3075_, v_options_3074_, v___x_3142_);
if (v___x_3143_ == 0)
{
lean_inc_ref(v_tempMark_3069_);
v___y_3132_ = v_a_3058_;
v_tempMark_3133_ = v_tempMark_3069_;
v___y_3134_ = v_a_3059_;
v___y_3135_ = v_a_3060_;
goto v___jp_3131_;
}
else
{
lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___y_3153_; uint8_t v___y_3154_; 
v___x_3144_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15);
lean_inc(v___x_3071_);
v___x_3145_ = l_Lean_mkFVar(v___x_3071_);
v___x_3146_ = l_Lean_MessageData_ofExpr(v___x_3145_);
v___x_3147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3147_, 0, v___x_3144_);
lean_ctor_set(v___x_3147_, 1, v___x_3146_);
v___x_3148_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17);
v___x_3149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3149_, 0, v___x_3147_);
lean_ctor_set(v___x_3149_, 1, v___x_3148_);
v___x_3150_ = l_Lean_LocalDecl_type(v_fst_3064_);
v___x_3151_ = l_Lean_MessageData_ofExpr(v___x_3150_);
v___x_3152_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3152_, 0, v___x_3149_);
lean_ctor_set(v___x_3152_, 1, v___x_3151_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(v___x_3141_, v___x_3152_, v_a_3058_, v_a_3059_, v_a_3060_);
v___y_3153_ = _res.v0;
v___y_3154_ = _res.v1;
}
if (v___y_3154_ == 0)
{
lean_object* v_snd_3155_; lean_object* v_tempMark_3156_; 
v_snd_3155_ = lean_ctor_get(v___y_3153_, 1);
lean_inc(v_snd_3155_);
lean_dec(v___y_3153_);
v_tempMark_3156_ = lean_ctor_get(v_snd_3155_, 0);
lean_inc_ref(v_tempMark_3156_);
v___y_3132_ = v_snd_3155_;
v_tempMark_3133_ = v_tempMark_3156_;
v___y_3134_ = v_a_3059_;
v___y_3135_ = v_a_3060_;
goto v___jp_3131_;
}
else
{
lean_dec_ref(v___f_3079_);
lean_dec(v___x_3071_);
lean_dec(v_snd_3065_);
lean_dec(v_fst_3064_);
struct lean_results_1 _res = {v___y_3153_, v___y_3154_};
return _res;
}
}
}
v___jp_3080_:
{
uint8_t v___x_3084_; 
v___x_3084_ = l_Lean_LocalDecl_isLet(v_fst_3064_, v___x_3077_);
if (v___x_3084_ == 0)
{
lean_object* v_tempMark_3085_; lean_object* v_doneMark_3086_; lean_object* v_newDecls_3087_; lean_object* v_newArgs_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3127_; 
v_tempMark_3085_ = lean_ctor_get(v___y_3081_, 0);
v_doneMark_3086_ = lean_ctor_get(v___y_3081_, 1);
v_newDecls_3087_ = lean_ctor_get(v___y_3081_, 2);
v_newArgs_3088_ = lean_ctor_get(v___y_3081_, 3);
v_isSharedCheck_3127_ = !lean_is_exclusive(v___y_3081_);
if (v_isSharedCheck_3127_ == 0)
{
v___x_3090_ = v___y_3081_;
v_isShared_3091_ = v_isSharedCheck_3127_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_newArgs_3088_);
lean_inc(v_newDecls_3087_);
lean_inc(v_doneMark_3086_);
lean_inc(v_tempMark_3085_);
lean_dec(v___y_3081_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3127_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3095_; 
v___x_3092_ = lean_box(0);
lean_inc(v___x_3071_);
v___x_3093_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(v_tempMark_3085_, v___x_3071_, v___x_3092_);
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 0, v___x_3093_);
v___x_3095_ = v___x_3090_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v___x_3093_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_doneMark_3086_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_newDecls_3087_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v_newArgs_3088_);
v___x_3095_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___y_3099_; uint8_t v___y_3100_; 
v___x_3096_ = l_Lean_LocalDecl_type(v_fst_3064_);
v___x_3097_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1);
v___x_3098_ = lean_st_mk_ref(v___x_3097_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v___f_3079_, v___x_3096_, v___x_3098_, v___x_3095_, v___y_3082_, v___y_3083_);
v___y_3099_ = _res.v0;
v___y_3100_ = _res.v1;
}
if (v___y_3100_ == 0)
{
lean_object* v_snd_3101_; lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3124_; 
v_snd_3101_ = lean_ctor_get(v___y_3099_, 1);
v_isSharedCheck_3124_ = !lean_is_exclusive(v___y_3099_);
if (v_isSharedCheck_3124_ == 0)
{
lean_object* v_unused_3125_; 
v_unused_3125_ = lean_ctor_get(v___y_3099_, 0);
lean_dec(v_unused_3125_);
v___x_3103_ = v___y_3099_;
v_isShared_3104_ = v_isSharedCheck_3124_;
goto v_resetjp_3102_;
}
else
{
lean_inc(v_snd_3101_);
lean_dec(v___y_3099_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3124_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3105_; lean_object* v_tempMark_3106_; lean_object* v_doneMark_3107_; lean_object* v_newDecls_3108_; lean_object* v_newArgs_3109_; lean_object* v___x_3111_; uint8_t v_isShared_3112_; uint8_t v_isSharedCheck_3123_; 
v___x_3105_ = lean_st_ref_get(v___x_3098_);
lean_dec(v___x_3098_);
lean_dec(v___x_3105_);
v_tempMark_3106_ = lean_ctor_get(v_snd_3101_, 0);
v_doneMark_3107_ = lean_ctor_get(v_snd_3101_, 1);
v_newDecls_3108_ = lean_ctor_get(v_snd_3101_, 2);
v_newArgs_3109_ = lean_ctor_get(v_snd_3101_, 3);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_snd_3101_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3111_ = v_snd_3101_;
v_isShared_3112_ = v_isSharedCheck_3123_;
goto v_resetjp_3110_;
}
else
{
lean_inc(v_newArgs_3109_);
lean_inc(v_newDecls_3108_);
lean_inc(v_doneMark_3107_);
lean_inc(v_tempMark_3106_);
lean_dec(v_snd_3101_);
v___x_3111_ = lean_box(0);
v_isShared_3112_ = v_isSharedCheck_3123_;
goto v_resetjp_3110_;
}
v_resetjp_3110_:
{
lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3117_; 
v___x_3113_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(v_doneMark_3107_, v___x_3071_, v___x_3092_);
v___x_3114_ = lean_array_push(v_newDecls_3108_, v_fst_3064_);
v___x_3115_ = lean_array_push(v_newArgs_3109_, v_snd_3065_);
if (v_isShared_3112_ == 0)
{
lean_ctor_set(v___x_3111_, 3, v___x_3115_);
lean_ctor_set(v___x_3111_, 2, v___x_3114_);
lean_ctor_set(v___x_3111_, 1, v___x_3113_);
v___x_3117_ = v___x_3111_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_tempMark_3106_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v___x_3113_);
lean_ctor_set(v_reuseFailAlloc_3122_, 2, v___x_3114_);
lean_ctor_set(v_reuseFailAlloc_3122_, 3, v___x_3115_);
v___x_3117_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
lean_object* v___x_3119_; 
if (v_isShared_3104_ == 0)
{
lean_ctor_set(v___x_3103_, 1, v___x_3117_);
lean_ctor_set(v___x_3103_, 0, v___x_3092_);
v___x_3119_ = v___x_3103_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3092_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v___x_3117_);
v___x_3119_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
uint8_t v_tag_3120_; 
v_tag_3120_ = 0;
struct lean_results_1 _res = {v___x_3119_, v_tag_3120_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_3098_);
lean_dec(v___x_3071_);
lean_dec(v_snd_3065_);
lean_dec(v_fst_3064_);
struct lean_results_1 _res = {v___y_3099_, v___y_3100_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3128_; 
lean_dec_ref(v___f_3079_);
lean_dec(v___x_3071_);
lean_dec(v_snd_3065_);
lean_dec(v_fst_3064_);
v___x_3128_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5);
return l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(v___x_3128_, v___y_3081_, v___y_3082_, v___y_3083_);
}
}
v___jp_3131_:
{
uint8_t v___x_3136_; 
v___x_3136_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_tempMark_3133_, v___x_3071_);
lean_dec_ref(v_tempMark_3133_);
if (v___x_3136_ == 0)
{
v___y_3081_ = v___y_3132_;
v___y_3082_ = v___y_3134_;
v___y_3083_ = v___y_3135_;
goto v___jp_3080_;
}
else
{
lean_object* v___x_3137_; lean_object* v___y_3138_; uint8_t v___y_3139_; 
lean_dec_ref(v___y_3132_);
v___x_3137_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(v___x_3137_, v___y_3134_, v___y_3135_);
v___y_3138_ = _res.v0;
v___y_3139_ = _res.v1;
}
if (v___y_3139_ == 0)
{
lean_object* v_snd_3140_; 
v_snd_3140_ = lean_ctor_get(v___y_3138_, 1);
lean_inc(v_snd_3140_);
lean_dec(v___y_3138_);
v___y_3081_ = v_snd_3140_;
v___y_3082_ = v___y_3134_;
v___y_3083_ = v___y_3135_;
goto v___jp_3080_;
}
else
{
lean_dec_ref(v___f_3079_);
lean_dec(v___x_3071_);
lean_dec(v_snd_3065_);
lean_dec(v_fst_3064_);
struct lean_results_1 _res = {v___y_3138_, v___y_3139_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3157_; lean_object* v___x_3159_; 
lean_dec(v___x_3071_);
lean_dec(v_snd_3065_);
lean_dec(v_fst_3064_);
lean_dec_ref(v_m_3056_);
v___x_3157_ = lean_box(0);
if (v_isShared_3068_ == 0)
{
lean_ctor_set(v___x_3067_, 1, v_a_3058_);
lean_ctor_set(v___x_3067_, 0, v___x_3157_);
v___x_3159_ = v___x_3067_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v___x_3157_);
lean_ctor_set(v_reuseFailAlloc_3161_, 1, v_a_3058_);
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
lean_object* v___x_3163_; lean_object* v___x_3164_; uint8_t v_tag_3165_; 
lean_dec(v___x_3062_);
lean_dec_ref(v_m_3056_);
v___x_3163_ = lean_box(0);
v___x_3164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3164_, 0, v___x_3163_);
lean_ctor_set(v___x_3164_, 1, v_a_3058_);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v___x_3164_, v_tag_3165_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0(uint8_t v___x_3166_, lean_object* v_m_3167_, lean_object* v_e_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_){
_start:
{
lean_object* v___y_3174_; uint8_t v___x_3178_; 
v___x_3178_ = l_Lean_Expr_hasFVar(v_e_3168_);
if (v___x_3178_ == 0)
{
lean_object* v___x_3179_; lean_object* v___x_3180_; uint8_t v_tag_3181_; 
lean_dec_ref(v_m_3167_);
v___x_3179_ = lean_box(v___x_3178_);
v___x_3180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3180_, 0, v___x_3179_);
lean_ctor_set(v___x_3180_, 1, v___y_3169_);
v_tag_3181_ = 0;
struct lean_results_1 _res = {v___x_3180_, v_tag_3181_};
return _res;
}
else
{
uint8_t v___x_3182_; 
v___x_3182_ = l_Lean_Expr_isFVar(v_e_3168_);
if (v___x_3182_ == 0)
{
lean_dec_ref(v_m_3167_);
v___y_3174_ = v___y_3169_;
goto v___jp_3173_;
}
else
{
lean_object* v___x_3183_; lean_object* v___y_3184_; uint8_t v___y_3185_; 
v___x_3183_ = l_Lean_Expr_fvarId_x21(v_e_3168_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(v_m_3167_, v___x_3183_, v___y_3169_, v___y_3170_, v___y_3171_);
v___y_3184_ = _res.v0;
v___y_3185_ = _res.v1;
}
lean_dec(v___x_3183_);
if (v___y_3185_ == 0)
{
lean_object* v_snd_3186_; 
v_snd_3186_ = lean_ctor_get(v___y_3184_, 1);
lean_inc(v_snd_3186_);
lean_dec(v___y_3184_);
v___y_3174_ = v_snd_3186_;
goto v___jp_3173_;
}
else
{
uint8_t v_tag_3187_; 
v_tag_3187_ = 1;
struct lean_results_1 _res = {v___y_3184_, v_tag_3187_};
return _res;
}
}
}
v___jp_3173_:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; uint8_t v_tag_3177_; 
v___x_3175_ = lean_box(v___x_3166_);
v___x_3176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3176_, 0, v___x_3175_);
lean_ctor_set(v___x_3176_, 1, v___y_3174_);
v_tag_3177_ = 0;
struct lean_results_1 _res = {v___x_3176_, v_tag_3177_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___boxed(lean_object* v_m_3188_, lean_object* v_fvarId_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v_res_3194_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(v_m_3188_, v_fvarId_3189_, v_a_3190_, v_a_3191_, v_a_3192_);
v_res_3194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3194_, 0, _res.v0);
}
lean_dec(v_a_3192_);
lean_dec_ref(v_a_3191_);
lean_dec(v_fvarId_3189_);
return v_res_3194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0(lean_object* v_00_u03b2_3195_, lean_object* v_m_3196_, lean_object* v_a_3197_){
_start:
{
lean_object* v___x_3198_; 
v___x_3198_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(v_m_3196_, v_a_3197_);
return v___x_3198_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___boxed(lean_object* v_00_u03b2_3199_, lean_object* v_m_3200_, lean_object* v_a_3201_){
_start:
{
lean_object* v_res_3202_; 
v_res_3202_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0(v_00_u03b2_3199_, v_m_3200_, v_a_3201_);
lean_dec(v_a_3201_);
lean_dec_ref(v_m_3200_);
return v_res_3202_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1(lean_object* v_00_u03b2_3203_, lean_object* v_m_3204_, lean_object* v_a_3205_){
_start:
{
uint8_t v___x_3206_; 
v___x_3206_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_m_3204_, v_a_3205_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___boxed(lean_object* v_00_u03b2_3207_, lean_object* v_m_3208_, lean_object* v_a_3209_){
_start:
{
uint8_t v_res_3210_; lean_object* v_r_3211_; 
v_res_3210_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1(v_00_u03b2_3207_, v_m_3208_, v_a_3209_);
lean_dec(v_a_3209_);
lean_dec_ref(v_m_3208_);
v_r_3211_ = lean_box(v_res_3210_);
return v_r_3211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2(lean_object* v_00_u03b2_3212_, lean_object* v_m_3213_, lean_object* v_a_3214_, lean_object* v_b_3215_){
_start:
{
lean_object* v___x_3216_; 
v___x_3216_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(v_m_3213_, v_a_3214_, v_b_3215_);
return v___x_3216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5(lean_object* v_00_u03b1_3217_, lean_object* v_msg_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(v_msg_3218_, v___y_3220_, v___y_3221_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___boxed(lean_object* v_00_u03b1_3225_, lean_object* v_msg_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_){
_start:
{
lean_object* v_res_3231_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5(v_00_u03b1_3225_, v_msg_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
v_res_3231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3231_, 0, _res.v0);
}
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec_ref(v___y_3227_);
return v_res_3231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0(lean_object* v_00_u03b2_3232_, lean_object* v_a_3233_, lean_object* v_x_3234_){
_start:
{
lean_object* v___x_3235_; 
v___x_3235_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(v_a_3233_, v_x_3234_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3236_, lean_object* v_a_3237_, lean_object* v_x_3238_){
_start:
{
lean_object* v_res_3239_; 
v_res_3239_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0(v_00_u03b2_3236_, v_a_3237_, v_x_3238_);
lean_dec(v_x_3238_);
lean_dec(v_a_3237_);
return v_res_3239_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2(lean_object* v_00_u03b2_3240_, lean_object* v_a_3241_, lean_object* v_x_3242_){
_start:
{
uint8_t v___x_3243_; 
v___x_3243_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_3241_, v_x_3242_);
return v___x_3243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3244_, lean_object* v_a_3245_, lean_object* v_x_3246_){
_start:
{
uint8_t v_res_3247_; lean_object* v_r_3248_; 
v_res_3247_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2(v_00_u03b2_3244_, v_a_3245_, v_x_3246_);
lean_dec(v_x_3246_);
lean_dec(v_a_3245_);
v_r_3248_ = lean_box(v_res_3247_);
return v_r_3248_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4(lean_object* v_00_u03b2_3249_, lean_object* v_data_3250_){
_start:
{
lean_object* v___x_3251_; 
v___x_3251_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(v_data_3250_);
return v___x_3251_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6(lean_object* v_00_u03b2_3252_, lean_object* v_m_3253_, lean_object* v_a_3254_){
_start:
{
lean_object* v___x_3255_; 
v___x_3255_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(v_m_3253_, v_a_3254_);
return v___x_3255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3256_, lean_object* v_m_3257_, lean_object* v_a_3258_){
_start:
{
lean_object* v_res_3259_; 
v_res_3259_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6(v_00_u03b2_3256_, v_m_3257_, v_a_3258_);
lean_dec_ref(v_a_3258_);
lean_dec_ref(v_m_3257_);
return v_res_3259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7(lean_object* v_00_u03b2_3260_, lean_object* v_m_3261_, lean_object* v_a_3262_, lean_object* v_b_3263_){
_start:
{
lean_object* v___x_3264_; 
v___x_3264_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(v_m_3261_, v_a_3262_, v_b_3263_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_3265_, lean_object* v_i_3266_, lean_object* v_source_3267_, lean_object* v_target_3268_){
_start:
{
lean_object* v___x_3269_; 
v___x_3269_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(v_i_3266_, v_source_3267_, v_target_3268_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_3270_, lean_object* v_a_3271_, lean_object* v_x_3272_){
_start:
{
lean_object* v___x_3273_; 
v___x_3273_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(v_a_3271_, v_x_3272_);
return v___x_3273_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3274_, lean_object* v_a_3275_, lean_object* v_x_3276_){
_start:
{
lean_object* v_res_3277_; 
v_res_3277_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9(v_00_u03b2_3274_, v_a_3275_, v_x_3276_);
lean_dec(v_x_3276_);
lean_dec_ref(v_a_3275_);
return v_res_3277_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11(lean_object* v_00_u03b2_3278_, lean_object* v_a_3279_, lean_object* v_x_3280_){
_start:
{
uint8_t v___x_3281_; 
v___x_3281_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(v_a_3279_, v_x_3280_);
return v___x_3281_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___boxed(lean_object* v_00_u03b2_3282_, lean_object* v_a_3283_, lean_object* v_x_3284_){
_start:
{
uint8_t v_res_3285_; lean_object* v_r_3286_; 
v_res_3285_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11(v_00_u03b2_3282_, v_a_3283_, v_x_3284_);
lean_dec(v_x_3284_);
lean_dec_ref(v_a_3283_);
v_r_3286_ = lean_box(v_res_3285_);
return v_r_3286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12(lean_object* v_00_u03b2_3287_, lean_object* v_data_3288_){
_start:
{
lean_object* v___x_3289_; 
v___x_3289_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(v_data_3288_);
return v___x_3289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13(lean_object* v_00_u03b2_3290_, lean_object* v_a_3291_, lean_object* v_b_3292_, lean_object* v_x_3293_){
_start:
{
lean_object* v___x_3294_; 
v___x_3294_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(v_a_3291_, v_b_3292_, v_x_3293_);
return v___x_3294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11(lean_object* v_00_u03b2_3295_, lean_object* v_x_3296_, lean_object* v_x_3297_){
_start:
{
lean_object* v___x_3298_; 
v___x_3298_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(v_x_3296_, v_x_3297_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17(lean_object* v_00_u03b2_3299_, lean_object* v_i_3300_, lean_object* v_source_3301_, lean_object* v_target_3302_){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(v_i_3300_, v_source_3301_, v_target_3302_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18(lean_object* v_00_u03b2_3304_, lean_object* v_x_3305_, lean_object* v_x_3306_){
_start:
{
lean_object* v___x_3307_; 
v___x_3307_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(v_x_3305_, v_x_3306_);
return v___x_3307_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(lean_object* v_msg_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_){
_start:
{
lean_object* v___f_3313_; lean_object* v___x_6175__overap_3314_; lean_object* v___x_3315_; 
v___f_3313_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___closed__0));
v___x_6175__overap_3314_ = lean_panic_fn_borrowed(v___f_3313_, v_msg_3309_);
lean_inc(v___y_3311_);
lean_inc_ref(v___y_3310_);
v___x_3315_ = lean_apply_3(v___x_6175__overap_3314_, v___y_3310_, v___y_3311_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3315_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3315_);
lean_dec_ref(v___x_3315_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___boxed(lean_object* v_msg_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_){
_start:
{
lean_object* v_res_3320_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(v_msg_3316_, v___y_3317_, v___y_3318_);
v_res_3320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3320_, 0, _res.v0);
}
lean_dec(v___y_3318_);
lean_dec_ref(v___y_3317_);
return v_res_3320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(lean_object* v_newDecls_3321_, lean_object* v_newArgs_3322_, lean_object* v_____r_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; uint8_t v_tag_3330_; 
v___x_3328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3328_, 0, v_newDecls_3321_);
lean_ctor_set(v___x_3328_, 1, v_newArgs_3322_);
v___x_3329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3328_);
lean_ctor_set(v___x_3329_, 1, v___y_3324_);
v_tag_3330_ = 0;
struct lean_results_1 _res = {v___x_3329_, v_tag_3330_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0___boxed(lean_object* v_newDecls_3331_, lean_object* v_newArgs_3332_, lean_object* v_____r_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_){
_start:
{
lean_object* v_res_3338_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(v_newDecls_3331_, v_newArgs_3332_, v_____r_3333_, v___y_3334_, v___y_3335_, v___y_3336_);
v_res_3338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3338_, 0, _res.v0);
}
lean_dec(v___y_3336_);
lean_dec_ref(v___y_3335_);
return v_res_3338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(lean_object* v_cls_3339_, lean_object* v_msg_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_){
_start:
{
lean_object* v_ref_3344_; lean_object* v___y_3345_; uint8_t v___y_3346_; lean_object* v___x_3347_; lean_object* v_traceState_3348_; lean_object* v_env_3349_; lean_object* v_nextMacroScope_3350_; lean_object* v_ngen_3351_; lean_object* v_auxDeclNGen_3352_; lean_object* v_cache_3353_; lean_object* v_recordedDeps_3354_; lean_object* v_messages_3355_; lean_object* v_infoState_3356_; lean_object* v_snapshotTasks_3357_; lean_object* v___x_3359_; uint8_t v_isShared_3360_; uint8_t v_isSharedCheck_3385_; 
v_ref_3344_ = lean_ctor_get(v___y_3341_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msg_3340_, v___y_3341_, v___y_3342_);
v___y_3345_ = _res.v0;
v___y_3346_ = _res.v1;
}
v___x_3347_ = lean_st_ref_take(v___y_3342_);
v_traceState_3348_ = lean_ctor_get(v___x_3347_, 4);
v_env_3349_ = lean_ctor_get(v___x_3347_, 0);
v_nextMacroScope_3350_ = lean_ctor_get(v___x_3347_, 1);
v_ngen_3351_ = lean_ctor_get(v___x_3347_, 2);
v_auxDeclNGen_3352_ = lean_ctor_get(v___x_3347_, 3);
v_cache_3353_ = lean_ctor_get(v___x_3347_, 5);
v_recordedDeps_3354_ = lean_ctor_get(v___x_3347_, 6);
v_messages_3355_ = lean_ctor_get(v___x_3347_, 7);
v_infoState_3356_ = lean_ctor_get(v___x_3347_, 8);
v_snapshotTasks_3357_ = lean_ctor_get(v___x_3347_, 9);
v_isSharedCheck_3385_ = !lean_is_exclusive(v___x_3347_);
if (v_isSharedCheck_3385_ == 0)
{
v___x_3359_ = v___x_3347_;
v_isShared_3360_ = v_isSharedCheck_3385_;
goto v_resetjp_3358_;
}
else
{
lean_inc(v_snapshotTasks_3357_);
lean_inc(v_infoState_3356_);
lean_inc(v_messages_3355_);
lean_inc(v_recordedDeps_3354_);
lean_inc(v_cache_3353_);
lean_inc(v_traceState_3348_);
lean_inc(v_auxDeclNGen_3352_);
lean_inc(v_ngen_3351_);
lean_inc(v_nextMacroScope_3350_);
lean_inc(v_env_3349_);
lean_dec(v___x_3347_);
v___x_3359_ = lean_box(0);
v_isShared_3360_ = v_isSharedCheck_3385_;
goto v_resetjp_3358_;
}
v_resetjp_3358_:
{
uint64_t v_tid_3361_; lean_object* v_traces_3362_; lean_object* v___x_3364_; uint8_t v_isShared_3365_; uint8_t v_isSharedCheck_3384_; 
v_tid_3361_ = lean_ctor_get_uint64(v_traceState_3348_, sizeof(void*)*1);
v_traces_3362_ = lean_ctor_get(v_traceState_3348_, 0);
v_isSharedCheck_3384_ = !lean_is_exclusive(v_traceState_3348_);
if (v_isSharedCheck_3384_ == 0)
{
v___x_3364_ = v_traceState_3348_;
v_isShared_3365_ = v_isSharedCheck_3384_;
goto v_resetjp_3363_;
}
else
{
lean_inc(v_traces_3362_);
lean_dec(v_traceState_3348_);
v___x_3364_ = lean_box(0);
v_isShared_3365_ = v_isSharedCheck_3384_;
goto v_resetjp_3363_;
}
v_resetjp_3363_:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; double v___x_3368_; uint8_t v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3377_; 
v___x_3366_ = lean_box(0);
v___x_3367_ = lean_box(0);
v___x_3368_ = lean_float_of_bits(0ULL);
v___x_3369_ = 0;
v___x_3370_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0));
v___x_3371_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3371_, 0, v_cls_3339_);
lean_ctor_set(v___x_3371_, 1, v___x_3367_);
lean_ctor_set(v___x_3371_, 2, v___x_3370_);
lean_ctor_set_float(v___x_3371_, sizeof(void*)*3, v___x_3368_);
lean_ctor_set_float(v___x_3371_, sizeof(void*)*3 + 8, v___x_3368_);
lean_ctor_set_uint8(v___x_3371_, sizeof(void*)*3 + 16, v___x_3369_);
v___x_3372_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1));
v___x_3373_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3371_);
lean_ctor_set(v___x_3373_, 1, v___y_3345_);
lean_ctor_set(v___x_3373_, 2, v___x_3372_);
lean_inc(v_ref_3344_);
v___x_3374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3374_, 0, v_ref_3344_);
lean_ctor_set(v___x_3374_, 1, v___x_3373_);
v___x_3375_ = l_Lean_PersistentArray_push___redArg(v_traces_3362_, v___x_3374_);
if (v_isShared_3365_ == 0)
{
lean_ctor_set(v___x_3364_, 0, v___x_3375_);
v___x_3377_ = v___x_3364_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3383_; 
v_reuseFailAlloc_3383_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3383_, 0, v___x_3375_);
lean_ctor_set_uint64(v_reuseFailAlloc_3383_, sizeof(void*)*1, v_tid_3361_);
v___x_3377_ = v_reuseFailAlloc_3383_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
lean_object* v___x_3379_; 
if (v_isShared_3360_ == 0)
{
lean_ctor_set(v___x_3359_, 4, v___x_3377_);
v___x_3379_ = v___x_3359_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v_env_3349_);
lean_ctor_set(v_reuseFailAlloc_3382_, 1, v_nextMacroScope_3350_);
lean_ctor_set(v_reuseFailAlloc_3382_, 2, v_ngen_3351_);
lean_ctor_set(v_reuseFailAlloc_3382_, 3, v_auxDeclNGen_3352_);
lean_ctor_set(v_reuseFailAlloc_3382_, 4, v___x_3377_);
lean_ctor_set(v_reuseFailAlloc_3382_, 5, v_cache_3353_);
lean_ctor_set(v_reuseFailAlloc_3382_, 6, v_recordedDeps_3354_);
lean_ctor_set(v_reuseFailAlloc_3382_, 7, v_messages_3355_);
lean_ctor_set(v_reuseFailAlloc_3382_, 8, v_infoState_3356_);
lean_ctor_set(v_reuseFailAlloc_3382_, 9, v_snapshotTasks_3357_);
v___x_3379_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
lean_object* v___x_3380_; uint8_t v_tag_3381_; 
v___x_3380_ = lean_st_ref_put(v___y_3342_, v___x_3379_);
v_tag_3381_ = 0;
struct lean_results_1 _res = {v___x_3366_, v_tag_3381_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6___boxed(lean_object* v_cls_3386_, lean_object* v_msg_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_){
_start:
{
lean_object* v_res_3391_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(v_cls_3386_, v_msg_3387_, v___y_3388_, v___y_3389_);
v_res_3391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3391_, 0, _res.v0);
}
lean_dec(v___y_3389_);
lean_dec_ref(v___y_3388_);
return v_res_3391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(size_t v_sz_3392_, size_t v_i_3393_, lean_object* v_bs_3394_){
_start:
{
uint8_t v___x_3395_; 
v___x_3395_ = lean_usize_dec_lt(v_i_3393_, v_sz_3392_);
if (v___x_3395_ == 0)
{
return v_bs_3394_;
}
else
{
lean_object* v_v_3396_; lean_object* v___x_3397_; lean_object* v_bs_x27_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; size_t v___x_3401_; size_t v___x_3402_; lean_object* v___x_3403_; 
v_v_3396_ = lean_array_uget(v_bs_3394_, v_i_3393_);
v___x_3397_ = lean_unsigned_to_nat(0u);
v_bs_x27_3398_ = lean_array_uset(v_bs_3394_, v_i_3393_, v___x_3397_);
v___x_3399_ = l_Lean_LocalDecl_fvarId(v_v_3396_);
lean_dec(v_v_3396_);
v___x_3400_ = l_Lean_mkFVar(v___x_3399_);
v___x_3401_ = ((size_t)1ULL);
v___x_3402_ = lean_usize_add(v_i_3393_, v___x_3401_);
v___x_3403_ = lean_array_uset(v_bs_x27_3398_, v_i_3393_, v___x_3400_);
v_i_3393_ = v___x_3402_;
v_bs_3394_ = v___x_3403_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4___boxed(lean_object* v_sz_3405_, lean_object* v_i_3406_, lean_object* v_bs_3407_){
_start:
{
size_t v_sz_boxed_3408_; size_t v_i_boxed_3409_; lean_object* v_res_3410_; 
v_sz_boxed_3408_ = lean_unbox_usize(v_sz_3405_);
lean_dec(v_sz_3405_);
v_i_boxed_3409_ = lean_unbox_usize(v_i_3406_);
lean_dec(v_i_3406_);
v_res_3410_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(v_sz_boxed_3408_, v_i_boxed_3409_, v_bs_3407_);
return v_res_3410_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(lean_object* v___x_3411_, lean_object* v_as_3412_, size_t v_sz_3413_, size_t v_i_3414_, lean_object* v_b_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v___x_3420_; 
v___x_3420_ = lean_usize_dec_lt(v_i_3414_, v_sz_3413_);
if (v___x_3420_ == 0)
{
lean_object* v___x_3421_; uint8_t v_tag_3422_; 
lean_dec_ref(v___x_3411_);
v___x_3421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3421_, 0, v_b_3415_);
lean_ctor_set(v___x_3421_, 1, v___y_3416_);
v_tag_3422_ = 0;
struct lean_results_1 _res = {v___x_3421_, v_tag_3422_};
return _res;
}
else
{
lean_object* v___x_3423_; lean_object* v_a_3424_; lean_object* v___x_3425_; lean_object* v___y_3426_; uint8_t v___y_3427_; 
v___x_3423_ = lean_box(0);
v_a_3424_ = lean_array_uget_borrowed(v_as_3412_, v_i_3414_);
v___x_3425_ = l_Lean_LocalDecl_fvarId(v_a_3424_);
lean_inc_ref(v___x_3411_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(v___x_3411_, v___x_3425_, v___y_3416_, v___y_3417_, v___y_3418_);
v___y_3426_ = _res.v0;
v___y_3427_ = _res.v1;
}
lean_dec(v___x_3425_);
if (v___y_3427_ == 0)
{
lean_object* v_snd_3428_; size_t v___x_3429_; size_t v___x_3430_; 
v_snd_3428_ = lean_ctor_get(v___y_3426_, 1);
lean_inc(v_snd_3428_);
lean_dec(v___y_3426_);
v___x_3429_ = ((size_t)1ULL);
v___x_3430_ = lean_usize_add(v_i_3414_, v___x_3429_);
v_i_3414_ = v___x_3430_;
v_b_3415_ = v___x_3423_;
v___y_3416_ = v_snd_3428_;
goto _start;
}
else
{
lean_dec_ref(v___x_3411_);
struct lean_results_1 _res = {v___y_3426_, v___y_3427_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3___boxed(lean_object* v___x_3433_, lean_object* v_as_3434_, lean_object* v_sz_3435_, lean_object* v_i_3436_, lean_object* v_b_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_){
_start:
{
size_t v_sz_boxed_3442_; size_t v_i_boxed_3443_; lean_object* v_res_3444_; 
v_sz_boxed_3442_ = lean_unbox_usize(v_sz_3435_);
lean_dec(v_sz_3435_);
v_i_boxed_3443_ = lean_unbox_usize(v_i_3436_);
lean_dec(v_i_3436_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(v___x_3433_, v_as_3434_, v_sz_boxed_3442_, v_i_boxed_3443_, v_b_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
v_res_3444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3444_, 0, _res.v0);
}
lean_dec(v___y_3440_);
lean_dec_ref(v___y_3439_);
lean_dec_ref(v_as_3434_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__5(lean_object* v_a_3445_, lean_object* v_a_3446_){
_start:
{
if (!lean_is_scalar(v_a_3445_))
{
lean_object* v_head_3448_; lean_object* v_tail_3449_; lean_object* v___x_3451_; uint8_t v_isShared_3452_; uint8_t v_isSharedCheck_3458_; 
v_head_3448_ = lean_ctor_get(v_a_3445_, 0);
v_tail_3449_ = lean_ctor_get(v_a_3445_, 1);
v_isSharedCheck_3458_ = !lean_is_exclusive(v_a_3445_);
if (v_isSharedCheck_3458_ == 0)
{
v___x_3451_ = v_a_3445_;
v_isShared_3452_ = v_isSharedCheck_3458_;
goto v_resetjp_3450_;
}
else
{
lean_inc(v_tail_3449_);
lean_inc(v_head_3448_);
lean_dec(v_a_3445_);
v___x_3451_ = lean_box(0);
v_isShared_3452_ = v_isSharedCheck_3458_;
goto v_resetjp_3450_;
}
v_resetjp_3450_:
{
lean_object* v___x_3453_; lean_object* v___x_3455_; 
v___x_3453_ = l_Lean_MessageData_ofExpr(v_head_3448_);
if (v_isShared_3452_ == 0)
{
lean_ctor_set(v___x_3451_, 1, v_a_3446_);
lean_ctor_set(v___x_3451_, 0, v___x_3453_);
v___x_3455_ = v___x_3451_;
goto v_reusejp_3454_;
}
else
{
lean_object* v_reuseFailAlloc_3457_; 
v_reuseFailAlloc_3457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3457_, 0, v___x_3453_);
lean_ctor_set(v_reuseFailAlloc_3457_, 1, v_a_3446_);
v___x_3455_ = v_reuseFailAlloc_3457_;
goto v_reusejp_3454_;
}
v_reusejp_3454_:
{
v_a_3445_ = v_tail_3449_;
v_a_3446_ = v___x_3455_;
goto _start;
}
}
}
else
{
lean_object* v___x_3447_; 
v___x_3447_ = l_List_reverse___redArg(v_a_3446_);
return v___x_3447_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(lean_object* v_a_3459_, lean_object* v_b_3460_, lean_object* v_x_3461_){
_start:
{
if (!lean_is_scalar(v_x_3461_))
{
lean_object* v_key_3462_; lean_object* v_value_3463_; lean_object* v_tail_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3476_; 
v_key_3462_ = lean_ctor_get(v_x_3461_, 0);
v_value_3463_ = lean_ctor_get(v_x_3461_, 1);
v_tail_3464_ = lean_ctor_get(v_x_3461_, 2);
v_isSharedCheck_3476_ = !lean_is_exclusive(v_x_3461_);
if (v_isSharedCheck_3476_ == 0)
{
v___x_3466_ = v_x_3461_;
v_isShared_3467_ = v_isSharedCheck_3476_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_tail_3464_);
lean_inc(v_value_3463_);
lean_inc(v_key_3462_);
lean_dec(v_x_3461_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3476_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
uint8_t v___x_3468_; 
v___x_3468_ = l_Lean_instBEqFVarId_beq(v_key_3462_, v_a_3459_);
if (v___x_3468_ == 0)
{
lean_object* v___x_3469_; lean_object* v___x_3471_; 
v___x_3469_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(v_a_3459_, v_b_3460_, v_tail_3464_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 2, v___x_3469_);
v___x_3471_ = v___x_3466_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_key_3462_);
lean_ctor_set(v_reuseFailAlloc_3472_, 1, v_value_3463_);
lean_ctor_set(v_reuseFailAlloc_3472_, 2, v___x_3469_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
else
{
lean_object* v___x_3474_; 
lean_dec(v_value_3463_);
lean_dec(v_key_3462_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v_b_3460_);
lean_ctor_set(v___x_3466_, 0, v_a_3459_);
v___x_3474_ = v___x_3466_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v_a_3459_);
lean_ctor_set(v_reuseFailAlloc_3475_, 1, v_b_3460_);
lean_ctor_set(v_reuseFailAlloc_3475_, 2, v_tail_3464_);
v___x_3474_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
return v___x_3474_;
}
}
}
}
else
{
lean_dec(v_b_3460_);
lean_dec(v_a_3459_);
return v_x_3461_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(lean_object* v_m_3477_, lean_object* v_a_3478_, lean_object* v_b_3479_){
_start:
{
lean_object* v_size_3480_; lean_object* v_buckets_3481_; lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3524_; 
v_size_3480_ = lean_ctor_get(v_m_3477_, 0);
v_buckets_3481_ = lean_ctor_get(v_m_3477_, 1);
v_isSharedCheck_3524_ = !lean_is_exclusive(v_m_3477_);
if (v_isSharedCheck_3524_ == 0)
{
v___x_3483_ = v_m_3477_;
v_isShared_3484_ = v_isSharedCheck_3524_;
goto v_resetjp_3482_;
}
else
{
lean_inc(v_buckets_3481_);
lean_inc(v_size_3480_);
lean_dec(v_m_3477_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3524_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
lean_object* v___x_3485_; uint64_t v___x_3486_; uint64_t v___x_3487_; uint64_t v___x_3488_; uint64_t v_fold_3489_; uint64_t v___x_3490_; uint64_t v___x_3491_; uint64_t v___x_3492_; size_t v___x_3493_; size_t v___x_3494_; size_t v___x_3495_; size_t v___x_3496_; size_t v___x_3497_; lean_object* v_bkt_3498_; uint8_t v___x_3499_; 
v___x_3485_ = lean_array_get_size(v_buckets_3481_);
v___x_3486_ = l_Lean_instHashableFVarId_hash(v_a_3478_);
v___x_3487_ = 32ULL;
v___x_3488_ = lean_uint64_shift_right(v___x_3486_, v___x_3487_);
v_fold_3489_ = lean_uint64_xor(v___x_3486_, v___x_3488_);
v___x_3490_ = 16ULL;
v___x_3491_ = lean_uint64_shift_right(v_fold_3489_, v___x_3490_);
v___x_3492_ = lean_uint64_xor(v_fold_3489_, v___x_3491_);
v___x_3493_ = lean_uint64_to_usize(v___x_3492_);
v___x_3494_ = lean_usize_of_nat(v___x_3485_);
v___x_3495_ = ((size_t)1ULL);
v___x_3496_ = lean_usize_sub(v___x_3494_, v___x_3495_);
v___x_3497_ = lean_usize_land(v___x_3493_, v___x_3496_);
v_bkt_3498_ = lean_array_uget_borrowed(v_buckets_3481_, v___x_3497_);
v___x_3499_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_3478_, v_bkt_3498_);
if (v___x_3499_ == 0)
{
lean_object* v___x_3500_; lean_object* v_size_x27_3501_; lean_object* v___x_3502_; lean_object* v_buckets_x27_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; uint8_t v___x_3509_; 
v___x_3500_ = lean_unsigned_to_nat(1u);
v_size_x27_3501_ = lean_nat_add(v_size_3480_, v___x_3500_);
lean_dec(v_size_3480_);
lean_inc(v_bkt_3498_);
v___x_3502_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3502_, 0, v_a_3478_);
lean_ctor_set(v___x_3502_, 1, v_b_3479_);
lean_ctor_set(v___x_3502_, 2, v_bkt_3498_);
v_buckets_x27_3503_ = lean_array_uset(v_buckets_3481_, v___x_3497_, v___x_3502_);
v___x_3504_ = lean_unsigned_to_nat(4u);
v___x_3505_ = lean_nat_mul(v_size_x27_3501_, v___x_3504_);
v___x_3506_ = lean_unsigned_to_nat(3u);
v___x_3507_ = lean_nat_div(v___x_3505_, v___x_3506_);
lean_dec(v___x_3505_);
v___x_3508_ = lean_array_get_size(v_buckets_x27_3503_);
v___x_3509_ = lean_nat_dec_le(v___x_3507_, v___x_3508_);
lean_dec(v___x_3507_);
if (v___x_3509_ == 0)
{
lean_object* v_val_3510_; lean_object* v___x_3512_; 
v_val_3510_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(v_buckets_x27_3503_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 1, v_val_3510_);
lean_ctor_set(v___x_3483_, 0, v_size_x27_3501_);
v___x_3512_ = v___x_3483_;
goto v_reusejp_3511_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v_size_x27_3501_);
lean_ctor_set(v_reuseFailAlloc_3513_, 1, v_val_3510_);
v___x_3512_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3511_;
}
v_reusejp_3511_:
{
return v___x_3512_;
}
}
else
{
lean_object* v___x_3515_; 
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 1, v_buckets_x27_3503_);
lean_ctor_set(v___x_3483_, 0, v_size_x27_3501_);
v___x_3515_ = v___x_3483_;
goto v_reusejp_3514_;
}
else
{
lean_object* v_reuseFailAlloc_3516_; 
v_reuseFailAlloc_3516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3516_, 0, v_size_x27_3501_);
lean_ctor_set(v_reuseFailAlloc_3516_, 1, v_buckets_x27_3503_);
v___x_3515_ = v_reuseFailAlloc_3516_;
goto v_reusejp_3514_;
}
v_reusejp_3514_:
{
return v___x_3515_;
}
}
}
else
{
lean_object* v___x_3517_; lean_object* v_buckets_x27_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3522_; 
lean_inc(v_bkt_3498_);
v___x_3517_ = lean_box(0);
v_buckets_x27_3518_ = lean_array_uset(v_buckets_3481_, v___x_3497_, v___x_3517_);
v___x_3519_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(v_a_3478_, v_b_3479_, v_bkt_3498_);
v___x_3520_ = lean_array_uset(v_buckets_x27_3518_, v___x_3497_, v___x_3519_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 1, v___x_3520_);
v___x_3522_ = v___x_3483_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v_size_3480_);
lean_ctor_set(v_reuseFailAlloc_3523_, 1, v___x_3520_);
v___x_3522_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
return v___x_3522_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(lean_object* v_as_3525_, size_t v_sz_3526_, size_t v_i_3527_, lean_object* v_b_3528_){
_start:
{
uint8_t v___x_3530_; 
v___x_3530_ = lean_usize_dec_lt(v_i_3527_, v_sz_3526_);
if (v___x_3530_ == 0)
{
uint8_t v_tag_3531_; 
v_tag_3531_ = 0;
struct lean_results_1 _res = {v_b_3528_, v_tag_3531_};
return _res;
}
else
{
lean_object* v_snd_3532_; lean_object* v_fst_3533_; lean_object* v___x_3535_; uint8_t v_isShared_3536_; uint8_t v_isSharedCheck_3569_; 
v_snd_3532_ = lean_ctor_get(v_b_3528_, 1);
v_fst_3533_ = lean_ctor_get(v_b_3528_, 0);
v_isSharedCheck_3569_ = !lean_is_exclusive(v_b_3528_);
if (v_isSharedCheck_3569_ == 0)
{
v___x_3535_ = v_b_3528_;
v_isShared_3536_ = v_isSharedCheck_3569_;
goto v_resetjp_3534_;
}
else
{
lean_inc(v_snd_3532_);
lean_inc(v_fst_3533_);
lean_dec(v_b_3528_);
v___x_3535_ = lean_box(0);
v_isShared_3536_ = v_isSharedCheck_3569_;
goto v_resetjp_3534_;
}
v_resetjp_3534_:
{
lean_object* v_array_3537_; lean_object* v_start_3538_; lean_object* v_stop_3539_; uint8_t v___x_3540_; 
v_array_3537_ = lean_ctor_get(v_snd_3532_, 0);
v_start_3538_ = lean_ctor_get(v_snd_3532_, 1);
v_stop_3539_ = lean_ctor_get(v_snd_3532_, 2);
v___x_3540_ = lean_nat_dec_lt(v_start_3538_, v_stop_3539_);
if (v___x_3540_ == 0)
{
lean_object* v___x_3542_; 
if (v_isShared_3536_ == 0)
{
v___x_3542_ = v___x_3535_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v_fst_3533_);
lean_ctor_set(v_reuseFailAlloc_3544_, 1, v_snd_3532_);
v___x_3542_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
uint8_t v_tag_3543_; 
v_tag_3543_ = 0;
struct lean_results_1 _res = {v___x_3542_, v_tag_3543_};
return _res;
}
}
else
{
lean_object* v___x_3546_; uint8_t v_isShared_3547_; uint8_t v_isSharedCheck_3565_; 
lean_inc(v_stop_3539_);
lean_inc(v_start_3538_);
lean_inc_ref(v_array_3537_);
v_isSharedCheck_3565_ = !lean_is_exclusive(v_snd_3532_);
if (v_isSharedCheck_3565_ == 0)
{
lean_object* v_unused_3566_; lean_object* v_unused_3567_; lean_object* v_unused_3568_; 
v_unused_3566_ = lean_ctor_get(v_snd_3532_, 2);
lean_dec(v_unused_3566_);
v_unused_3567_ = lean_ctor_get(v_snd_3532_, 1);
lean_dec(v_unused_3567_);
v_unused_3568_ = lean_ctor_get(v_snd_3532_, 0);
lean_dec(v_unused_3568_);
v___x_3546_ = v_snd_3532_;
v_isShared_3547_ = v_isSharedCheck_3565_;
goto v_resetjp_3545_;
}
else
{
lean_dec(v_snd_3532_);
v___x_3546_ = lean_box(0);
v_isShared_3547_ = v_isSharedCheck_3565_;
goto v_resetjp_3545_;
}
v_resetjp_3545_:
{
lean_object* v_a_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3553_; 
v_a_3548_ = lean_array_uget_borrowed(v_as_3525_, v_i_3527_);
v___x_3549_ = lean_array_fget(v_array_3537_, v_start_3538_);
v___x_3550_ = lean_unsigned_to_nat(1u);
v___x_3551_ = lean_nat_add(v_start_3538_, v___x_3550_);
lean_dec(v_start_3538_);
if (v_isShared_3547_ == 0)
{
lean_ctor_set(v___x_3546_, 1, v___x_3551_);
v___x_3553_ = v___x_3546_;
goto v_reusejp_3552_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v_array_3537_);
lean_ctor_set(v_reuseFailAlloc_3564_, 1, v___x_3551_);
lean_ctor_set(v_reuseFailAlloc_3564_, 2, v_stop_3539_);
v___x_3553_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3552_;
}
v_reusejp_3552_:
{
lean_object* v___x_3554_; lean_object* v___x_3556_; 
v___x_3554_ = l_Lean_LocalDecl_fvarId(v_a_3548_);
lean_inc(v_a_3548_);
if (v_isShared_3536_ == 0)
{
lean_ctor_set(v___x_3535_, 1, v___x_3549_);
lean_ctor_set(v___x_3535_, 0, v_a_3548_);
v___x_3556_ = v___x_3535_;
goto v_reusejp_3555_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v_a_3548_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v___x_3549_);
v___x_3556_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3555_;
}
v_reusejp_3555_:
{
lean_object* v___x_3557_; lean_object* v___x_3558_; size_t v___x_3559_; size_t v___x_3560_; 
v___x_3557_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(v_fst_3533_, v___x_3554_, v___x_3556_);
v___x_3558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3558_, 0, v___x_3557_);
lean_ctor_set(v___x_3558_, 1, v___x_3553_);
v___x_3559_ = ((size_t)1ULL);
v___x_3560_ = lean_usize_add(v_i_3527_, v___x_3559_);
v_i_3527_ = v___x_3560_;
v_b_3528_ = v___x_3558_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg___boxed(lean_object* v_as_3570_, lean_object* v_sz_3571_, lean_object* v_i_3572_, lean_object* v_b_3573_, lean_object* v___y_3574_){
_start:
{
size_t v_sz_boxed_3575_; size_t v_i_boxed_3576_; lean_object* v_res_3577_; 
v_sz_boxed_3575_ = lean_unbox_usize(v_sz_3571_);
lean_dec(v_sz_3571_);
v_i_boxed_3576_ = lean_unbox_usize(v_i_3572_);
lean_dec(v_i_3572_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_as_3570_, v_sz_boxed_3575_, v_i_boxed_3576_, v_b_3573_);
v_res_3577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3577_, 0, _res.v0);
}
lean_dec_ref(v_as_3570_);
return v_res_3577_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2(void){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3580_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__1));
v___x_3581_ = lean_unsigned_to_nat(2u);
v___x_3582_ = lean_unsigned_to_nat(372u);
v___x_3583_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0));
v___x_3584_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3585_ = l_mkPanicMessageWithDecl(v___x_3584_, v___x_3583_, v___x_3582_, v___x_3581_, v___x_3580_);
return v___x_3585_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4(void){
_start:
{
lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v___x_3587_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__3));
v___x_3588_ = lean_unsigned_to_nat(2u);
v___x_3589_ = lean_unsigned_to_nat(373u);
v___x_3590_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0));
v___x_3591_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3592_ = l_mkPanicMessageWithDecl(v___x_3591_, v___x_3590_, v___x_3589_, v___x_3588_, v___x_3587_);
return v___x_3592_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5(void){
_start:
{
lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3593_ = lean_box(0);
v___x_3594_ = lean_unsigned_to_nat(16u);
v___x_3595_ = lean_mk_array(v___x_3594_, v___x_3593_);
return v___x_3595_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6(void){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; 
v___x_3596_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5);
v___x_3597_ = lean_unsigned_to_nat(0u);
v___x_3598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3598_, 0, v___x_3597_);
lean_ctor_set(v___x_3598_, 1, v___x_3596_);
return v___x_3598_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8(void){
_start:
{
lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___x_3600_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__7));
v___x_3601_ = l_Lean_stringToMessageData(v___x_3600_);
return v___x_3601_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10(void){
_start:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___x_3603_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__9));
v___x_3604_ = l_Lean_stringToMessageData(v___x_3603_);
return v___x_3604_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(lean_object* v_sortedDecls_3605_, lean_object* v_sortedArgs_3606_, lean_object* v_toSortDecls_3607_, lean_object* v_toSortArgs_3608_, lean_object* v_a_3609_, lean_object* v_a_3610_){
_start:
{
lean_object* v___y_3613_; lean_object* v___y_3620_; lean_object* v___y_3621_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v_snd_3624_; lean_object* v___x_3626_; lean_object* v___x_3627_; uint8_t v___x_3628_; 
v___x_3626_ = lean_array_get_size(v_sortedDecls_3605_);
v___x_3627_ = lean_array_get_size(v_sortedArgs_3606_);
v___x_3628_ = lean_nat_dec_eq(v___x_3626_, v___x_3627_);
if (v___x_3628_ == 0)
{
lean_object* v___x_3629_; 
lean_dec_ref(v_toSortArgs_3608_);
lean_dec_ref(v_sortedArgs_3606_);
lean_dec_ref(v_sortedDecls_3605_);
v___x_3629_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2);
return l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(v___x_3629_, v_a_3609_, v_a_3610_);
}
else
{
lean_object* v___x_3632_; lean_object* v___x_3633_; uint8_t v___x_3634_; 
v___x_3632_ = lean_array_get_size(v_toSortDecls_3607_);
v___x_3633_ = lean_array_get_size(v_toSortArgs_3608_);
v___x_3634_ = lean_nat_dec_eq(v___x_3632_, v___x_3633_);
if (v___x_3634_ == 0)
{
lean_object* v___x_3635_; 
lean_dec_ref(v_toSortArgs_3608_);
lean_dec_ref(v_sortedArgs_3606_);
lean_dec_ref(v_sortedDecls_3605_);
v___x_3635_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4);
return l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(v___x_3635_, v_a_3609_, v_a_3610_);
}
else
{
lean_object* v___x_3638_; uint8_t v___x_3639_; 
v___x_3638_ = lean_unsigned_to_nat(0u);
v___x_3639_ = lean_nat_dec_eq(v___x_3632_, v___x_3638_);
if (v___x_3639_ == 0)
{
lean_object* v_toCold_3640_; lean_object* v_options_3641_; lean_object* v_inheritedTraceOptions_3642_; uint8_t v_hasTrace_3643_; lean_object* v___x_3644_; lean_object* v_cls_3645_; lean_object* v___y_3647_; lean_object* v___y_3648_; 
v_toCold_3640_ = lean_ctor_get(v_a_3609_, 0);
v_options_3641_ = lean_ctor_get(v_toCold_3640_, 2);
v_inheritedTraceOptions_3642_ = lean_ctor_get(v_toCold_3640_, 11);
v_hasTrace_3643_ = lean_ctor_get_uint8(v_options_3641_, sizeof(void*)*1);
v___x_3644_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v_cls_3645_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
if (v_hasTrace_3643_ == 0)
{
v___y_3647_ = v_a_3609_;
v___y_3648_ = v_a_3610_;
goto v___jp_3646_;
}
else
{
lean_object* v___x_3714_; uint8_t v___x_3715_; 
v___x_3714_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13);
v___x_3715_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3642_, v_options_3641_, v___x_3714_);
if (v___x_3715_ == 0)
{
v___y_3647_ = v_a_3609_;
v___y_3648_ = v_a_3610_;
goto v___jp_3646_;
}
else
{
lean_object* v___x_3716_; lean_object* v___y_3717_; uint8_t v___y_3718_; 
v___x_3716_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(v_cls_3645_, v___x_3716_, v_a_3609_, v_a_3610_);
v___y_3717_ = _res.v0;
v___y_3718_ = _res.v1;
}
if (v___y_3718_ == 0)
{
lean_dec(v___y_3717_);
v___y_3647_ = v_a_3609_;
v___y_3648_ = v_a_3610_;
goto v___jp_3646_;
}
else
{
uint8_t v_tag_3719_; 
lean_dec_ref(v_toSortArgs_3608_);
lean_dec_ref(v_sortedArgs_3606_);
lean_dec_ref(v_sortedDecls_3605_);
v_tag_3719_ = 1;
struct lean_results_1 _res = {v___y_3717_, v_tag_3719_};
return _res;
}
}
}
v___jp_3646_:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; size_t v_sz_3652_; size_t v___x_3653_; lean_object* v___y_3654_; uint8_t v___y_3655_; 
v___x_3649_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6);
v___x_3650_ = l_Array_toSubarray___redArg(v_sortedArgs_3606_, v___x_3638_, v___x_3627_);
v___x_3651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3651_, 0, v___x_3649_);
lean_ctor_set(v___x_3651_, 1, v___x_3650_);
v_sz_3652_ = lean_array_size(v_sortedDecls_3605_);
v___x_3653_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_sortedDecls_3605_, v_sz_3652_, v___x_3653_, v___x_3651_);
v___y_3654_ = _res.v0;
v___y_3655_ = _res.v1;
}
if (v___y_3655_ == 0)
{
lean_object* v_fst_3656_; lean_object* v___x_3658_; uint8_t v_isShared_3659_; uint8_t v_isSharedCheck_3711_; 
v_fst_3656_ = lean_ctor_get(v___y_3654_, 0);
v_isSharedCheck_3711_ = !lean_is_exclusive(v___y_3654_);
if (v_isSharedCheck_3711_ == 0)
{
lean_object* v_unused_3712_; 
v_unused_3712_ = lean_ctor_get(v___y_3654_, 1);
lean_dec(v_unused_3712_);
v___x_3658_ = v___y_3654_;
v_isShared_3659_ = v_isSharedCheck_3711_;
goto v_resetjp_3657_;
}
else
{
lean_inc(v_fst_3656_);
lean_dec(v___y_3654_);
v___x_3658_ = lean_box(0);
v_isShared_3659_ = v_isSharedCheck_3711_;
goto v_resetjp_3657_;
}
v_resetjp_3657_:
{
lean_object* v___x_3660_; lean_object* v___x_3662_; 
v___x_3660_ = l_Array_toSubarray___redArg(v_toSortArgs_3608_, v___x_3638_, v___x_3633_);
if (v_isShared_3659_ == 0)
{
lean_ctor_set(v___x_3658_, 1, v___x_3660_);
v___x_3662_ = v___x_3658_;
goto v_reusejp_3661_;
}
else
{
lean_object* v_reuseFailAlloc_3710_; 
v_reuseFailAlloc_3710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3710_, 0, v_fst_3656_);
lean_ctor_set(v_reuseFailAlloc_3710_, 1, v___x_3660_);
v___x_3662_ = v_reuseFailAlloc_3710_;
goto v_reusejp_3661_;
}
v_reusejp_3661_:
{
size_t v_sz_3663_; lean_object* v___y_3664_; uint8_t v___y_3665_; 
v_sz_3663_ = lean_array_size(v_toSortDecls_3607_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_toSortDecls_3607_, v_sz_3663_, v___x_3653_, v___x_3662_);
v___y_3664_ = _res.v0;
v___y_3665_ = _res.v1;
}
if (v___y_3665_ == 0)
{
lean_object* v_fst_3666_; lean_object* v_size_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___y_3671_; uint8_t v___y_3672_; 
v_fst_3666_ = lean_ctor_get(v___y_3664_, 0);
lean_inc_n(v_fst_3666_, 2);
lean_dec(v___y_3664_);
v_size_3667_ = lean_ctor_get(v_fst_3666_, 0);
v___x_3668_ = lean_mk_empty_array_with_capacity(v_size_3667_);
lean_inc_ref(v___x_3668_);
v___x_3669_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3669_, 0, v___x_3644_);
lean_ctor_set(v___x_3669_, 1, v___x_3644_);
lean_ctor_set(v___x_3669_, 2, v___x_3668_);
lean_ctor_set(v___x_3669_, 3, v___x_3668_);
v___x_3670_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(v_fst_3666_, v_sortedDecls_3605_, v_sz_3652_, v___x_3653_, v___x_3670_, v___x_3669_, v___y_3647_, v___y_3648_);
v___y_3671_ = _res.v0;
v___y_3672_ = _res.v1;
}
lean_dec_ref(v_sortedDecls_3605_);
if (v___y_3672_ == 0)
{
lean_object* v_snd_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v_snd_3673_ = lean_ctor_get(v___y_3671_, 1);
lean_inc(v_snd_3673_);
lean_dec(v___y_3671_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(v_fst_3666_, v_toSortDecls_3607_, v_sz_3663_, v___x_3653_, v___x_3670_, v_snd_3673_, v___y_3647_, v___y_3648_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
lean_object* v_snd_3676_; lean_object* v___x_3678_; uint8_t v_isShared_3679_; uint8_t v_isSharedCheck_3705_; 
v_snd_3676_ = lean_ctor_get(v___y_3674_, 1);
v_isSharedCheck_3705_ = !lean_is_exclusive(v___y_3674_);
if (v_isSharedCheck_3705_ == 0)
{
lean_object* v_unused_3706_; 
v_unused_3706_ = lean_ctor_get(v___y_3674_, 0);
lean_dec(v_unused_3706_);
v___x_3678_ = v___y_3674_;
v_isShared_3679_ = v_isSharedCheck_3705_;
goto v_resetjp_3677_;
}
else
{
lean_inc(v_snd_3676_);
lean_dec(v___y_3674_);
v___x_3678_ = lean_box(0);
v_isShared_3679_ = v_isSharedCheck_3705_;
goto v_resetjp_3677_;
}
v_resetjp_3677_:
{
lean_object* v_toCold_3680_; lean_object* v_options_3681_; lean_object* v_newDecls_3682_; lean_object* v_newArgs_3683_; lean_object* v_inheritedTraceOptions_3684_; uint8_t v_hasTrace_3685_; lean_object* v___f_3686_; 
v_toCold_3680_ = lean_ctor_get(v___y_3647_, 0);
v_options_3681_ = lean_ctor_get(v_toCold_3680_, 2);
v_newDecls_3682_ = lean_ctor_get(v_snd_3676_, 2);
v_newArgs_3683_ = lean_ctor_get(v_snd_3676_, 3);
v_inheritedTraceOptions_3684_ = lean_ctor_get(v_toCold_3680_, 11);
v_hasTrace_3685_ = lean_ctor_get_uint8(v_options_3681_, sizeof(void*)*1);
lean_inc_ref(v_newArgs_3683_);
lean_inc_ref(v_newDecls_3682_);
v___f_3686_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3686_, 0, v_newDecls_3682_);
lean_closure_set(v___f_3686_, 1, v_newArgs_3683_);
if (v_hasTrace_3685_ == 0)
{
lean_del_object(v___x_3678_);
v___y_3620_ = v___x_3670_;
v___y_3621_ = v___f_3686_;
v___y_3622_ = v___y_3647_;
v___y_3623_ = v___y_3648_;
v_snd_3624_ = v_snd_3676_;
goto v___jp_3619_;
}
else
{
lean_object* v___x_3687_; uint8_t v___x_3688_; 
v___x_3687_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13);
v___x_3688_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3684_, v_options_3681_, v___x_3687_);
if (v___x_3688_ == 0)
{
lean_del_object(v___x_3678_);
v___y_3620_ = v___x_3670_;
v___y_3621_ = v___f_3686_;
v___y_3622_ = v___y_3647_;
v___y_3623_ = v___y_3648_;
v_snd_3624_ = v_snd_3676_;
goto v___jp_3619_;
}
else
{
lean_object* v___x_3689_; size_t v_sz_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3697_; 
lean_inc_ref(v_newArgs_3683_);
lean_inc_ref_n(v_newDecls_3682_, 2);
lean_dec_ref(v___f_3686_);
v___x_3689_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8);
v_sz_3690_ = lean_array_size(v_newDecls_3682_);
v___x_3691_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(v_sz_3690_, v___x_3653_, v_newDecls_3682_);
v___x_3692_ = lean_array_to_list(v___x_3691_);
v___x_3693_ = lean_box(0);
v___x_3694_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__5(v___x_3692_, v___x_3693_);
v___x_3695_ = l_Lean_MessageData_ofList(v___x_3694_);
if (v_isShared_3679_ == 0)
{
lean_ctor_set_tag(v___x_3678_, 8);
lean_ctor_set(v___x_3678_, 1, v___x_3695_);
lean_ctor_set(v___x_3678_, 0, v___x_3689_);
v___x_3697_ = v___x_3678_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v___x_3689_);
lean_ctor_set(v_reuseFailAlloc_3704_, 1, v___x_3695_);
v___x_3697_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
lean_object* v___y_3698_; uint8_t v___y_3699_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(v_cls_3645_, v___x_3697_, v_snd_3676_, v___y_3647_, v___y_3648_);
v___y_3698_ = _res.v0;
v___y_3699_ = _res.v1;
}
if (v___y_3699_ == 0)
{
lean_object* v_fst_3700_; lean_object* v_snd_3701_; lean_object* v___x_3702_; 
v_fst_3700_ = lean_ctor_get(v___y_3698_, 0);
lean_inc(v_fst_3700_);
v_snd_3701_ = lean_ctor_get(v___y_3698_, 1);
lean_inc(v_snd_3701_);
lean_dec(v___y_3698_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(v_newDecls_3682_, v_newArgs_3683_, v_fst_3700_, v_snd_3701_, v___y_3647_, v___y_3648_);
v___x_3702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3702_, 0, _res.v0);
}
v___y_3613_ = v___x_3702_;
goto v___jp_3612_;
}
else
{
uint8_t v_tag_3703_; 
lean_dec_ref(v_newArgs_3683_);
lean_dec_ref(v_newDecls_3682_);
v_tag_3703_ = 1;
struct lean_results_1 _res = {v___y_3698_, v_tag_3703_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3707_; 
v_tag_3707_ = 1;
struct lean_results_1 _res = {v___y_3674_, v_tag_3707_};
return _res;
}
}
else
{
uint8_t v_tag_3708_; 
lean_dec(v_fst_3666_);
v_tag_3708_ = 1;
struct lean_results_1 _res = {v___y_3671_, v_tag_3708_};
return _res;
}
}
else
{
uint8_t v_tag_3709_; 
lean_dec_ref(v_sortedDecls_3605_);
v_tag_3709_ = 1;
struct lean_results_1 _res = {v___y_3664_, v_tag_3709_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3713_; 
lean_dec_ref(v_toSortArgs_3608_);
lean_dec_ref(v_sortedDecls_3605_);
v_tag_3713_ = 1;
struct lean_results_1 _res = {v___y_3654_, v_tag_3713_};
return _res;
}
}
}
else
{
lean_object* v___x_3720_; uint8_t v_tag_3721_; 
lean_dec_ref(v_toSortArgs_3608_);
v___x_3720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3720_, 0, v_sortedDecls_3605_);
lean_ctor_set(v___x_3720_, 1, v_sortedArgs_3606_);
v_tag_3721_ = 0;
struct lean_results_1 _res = {v___x_3720_, v_tag_3721_};
return _res;
}
}
}
v___jp_3612_:
{
if (lean_ptr_tag(v___y_3613_) == 0)
{
lean_object* v_a_3614_; lean_object* v_fst_3615_; uint8_t v_tag_3616_; 
v_a_3614_ = lean_ctor_get(v___y_3613_, 0);
lean_inc(v_a_3614_);
lean_dec_ref_known(v___y_3613_, 1);
v_fst_3615_ = lean_ctor_get(v_a_3614_, 0);
lean_inc(v_fst_3615_);
lean_dec(v_a_3614_);
v_tag_3616_ = 0;
struct lean_results_1 _res = {v_fst_3615_, v_tag_3616_};
return _res;
}
else
{
lean_object* v_a_3617_; uint8_t v_tag_3618_; 
v_a_3617_ = lean_ctor_get(v___y_3613_, 0);
lean_inc(v_a_3617_);
lean_dec_ref_known(v___y_3613_, 1);
v_tag_3618_ = 1;
struct lean_results_1 _res = {v_a_3617_, v_tag_3618_};
return _res;
}
}
v___jp_3619_:
{
lean_object* v___x_3625_; 
lean_inc(v___y_3623_);
lean_inc_ref(v___y_3622_);
v___x_3625_ = lean_apply_5(v___y_3621_, v___y_3620_, v_snd_3624_, v___y_3622_, v___y_3623_, lean_box(0));
v___y_3613_ = v___x_3625_;
goto v___jp_3612_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___boxed(lean_object* v_sortedDecls_3722_, lean_object* v_sortedArgs_3723_, lean_object* v_toSortDecls_3724_, lean_object* v_toSortArgs_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_){
_start:
{
lean_object* v_res_3729_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(v_sortedDecls_3722_, v_sortedArgs_3723_, v_toSortDecls_3724_, v_toSortArgs_3725_, v_a_3726_, v_a_3727_);
v_res_3729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3729_, 0, _res.v0);
}
lean_dec(v_a_3727_);
lean_dec_ref(v_a_3726_);
lean_dec_ref(v_toSortDecls_3724_);
return v_res_3729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0(lean_object* v_00_u03b2_3730_, lean_object* v_m_3731_, lean_object* v_a_3732_, lean_object* v_b_3733_){
_start:
{
lean_object* v___x_3734_; 
v___x_3734_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(v_m_3731_, v_a_3732_, v_b_3733_);
return v___x_3734_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2(lean_object* v_as_3735_, size_t v_sz_3736_, size_t v_i_3737_, lean_object* v_b_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_as_3735_, v_sz_3736_, v_i_3737_, v_b_3738_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___boxed(lean_object* v_as_3744_, lean_object* v_sz_3745_, lean_object* v_i_3746_, lean_object* v_b_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_){
_start:
{
size_t v_sz_boxed_3751_; size_t v_i_boxed_3752_; lean_object* v_res_3753_; 
v_sz_boxed_3751_ = lean_unbox_usize(v_sz_3745_);
lean_dec(v_sz_3745_);
v_i_boxed_3752_ = lean_unbox_usize(v_i_3746_);
lean_dec(v_i_3746_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2(v_as_3744_, v_sz_boxed_3751_, v_i_boxed_3752_, v_b_3747_, v___y_3748_, v___y_3749_);
v_res_3753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3753_, 0, _res.v0);
}
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec_ref(v_as_3744_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0(lean_object* v_00_u03b2_3754_, lean_object* v_a_3755_, lean_object* v_b_3756_, lean_object* v_x_3757_){
_start:
{
lean_object* v___x_3758_; 
v___x_3758_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(v_a_3755_, v_b_3756_, v_x_3757_);
return v___x_3758_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(lean_object* v_msg_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_){
_start:
{
lean_object* v___f_3766_; lean_object* v___x_1475__overap_3767_; lean_object* v___x_3768_; 
v___f_3766_ = ((lean_object*)(l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0));
v___x_1475__overap_3767_ = lean_panic_fn_borrowed(v___f_3766_, v_msg_3760_);
lean_inc(v___y_3764_);
lean_inc_ref(v___y_3763_);
lean_inc(v___y_3762_);
lean_inc_ref(v___y_3761_);
v___x_3768_ = lean_apply_5(v___x_1475__overap_3767_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3768_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3768_);
lean_dec_ref(v___x_3768_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___boxed(lean_object* v_msg_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_){
_start:
{
lean_object* v_res_3775_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(v_msg_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_);
v_res_3775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3775_, 0, _res.v0);
}
lean_dec(v___y_3773_);
lean_dec_ref(v___y_3772_);
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
return v_res_3775_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(lean_object* v_as_3776_, size_t v_i_3777_, size_t v_stop_3778_){
_start:
{
uint8_t v___x_3783_; 
v___x_3783_ = lean_usize_dec_eq(v_i_3777_, v_stop_3778_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; 
v___x_3784_ = lean_array_uget_borrowed(v_as_3776_, v_i_3777_);
if (!lean_is_scalar(v___x_3784_))
{
lean_object* v_val_3785_; uint8_t v___x_3786_; 
v_val_3785_ = lean_ctor_get(v___x_3784_, 0);
v___x_3786_ = l_Lean_LocalDecl_isLet(v_val_3785_, v___x_3783_);
if (v___x_3786_ == 0)
{
goto v___jp_3779_;
}
else
{
return v___x_3786_;
}
}
else
{
goto v___jp_3779_;
}
}
else
{
uint8_t v___x_3787_; 
v___x_3787_ = 0;
return v___x_3787_;
}
v___jp_3779_:
{
size_t v___x_3780_; size_t v___x_3781_; 
v___x_3780_ = ((size_t)1ULL);
v___x_3781_ = lean_usize_add(v_i_3777_, v___x_3780_);
v_i_3777_ = v___x_3781_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1___boxed(lean_object* v_as_3788_, lean_object* v_i_3789_, lean_object* v_stop_3790_){
_start:
{
size_t v_i_boxed_3791_; size_t v_stop_boxed_3792_; uint8_t v_res_3793_; lean_object* v_r_3794_; 
v_i_boxed_3791_ = lean_unbox_usize(v_i_3789_);
lean_dec(v_i_3789_);
v_stop_boxed_3792_ = lean_unbox_usize(v_stop_3790_);
lean_dec(v_stop_3790_);
v_res_3793_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(v_as_3788_, v_i_boxed_3791_, v_stop_boxed_3792_);
lean_dec_ref(v_as_3788_);
v_r_3794_ = lean_box(v_res_3793_);
return v_r_3794_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(lean_object* v_x_3795_){
_start:
{
if (lean_ptr_tag(v_x_3795_) == 0)
{
lean_object* v_cs_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; uint8_t v___x_3799_; 
v_cs_3796_ = lean_ctor_get(v_x_3795_, 0);
v___x_3797_ = lean_unsigned_to_nat(0u);
v___x_3798_ = lean_array_get_size(v_cs_3796_);
v___x_3799_ = lean_nat_dec_lt(v___x_3797_, v___x_3798_);
if (v___x_3799_ == 0)
{
return v___x_3799_;
}
else
{
size_t v___x_3800_; size_t v___x_3801_; uint8_t v___x_3802_; 
v___x_3800_ = ((size_t)0ULL);
v___x_3801_ = lean_usize_of_nat(v___x_3798_);
v___x_3802_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(v_cs_3796_, v___x_3800_, v___x_3801_);
return v___x_3802_;
}
}
else
{
lean_object* v_vs_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; uint8_t v___x_3806_; 
v_vs_3803_ = lean_ctor_get(v_x_3795_, 0);
v___x_3804_ = lean_unsigned_to_nat(0u);
v___x_3805_ = lean_array_get_size(v_vs_3803_);
v___x_3806_ = lean_nat_dec_lt(v___x_3804_, v___x_3805_);
if (v___x_3806_ == 0)
{
return v___x_3806_;
}
else
{
size_t v___x_3807_; size_t v___x_3808_; uint8_t v___x_3809_; 
v___x_3807_ = ((size_t)0ULL);
v___x_3808_ = lean_usize_of_nat(v___x_3805_);
v___x_3809_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(v_vs_3803_, v___x_3807_, v___x_3808_);
return v___x_3809_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(lean_object* v_as_3810_, size_t v_i_3811_, size_t v_stop_3812_){
_start:
{
uint8_t v___x_3813_; 
v___x_3813_ = lean_usize_dec_eq(v_i_3811_, v_stop_3812_);
if (v___x_3813_ == 0)
{
lean_object* v___x_3814_; uint8_t v___x_3815_; 
v___x_3814_ = lean_array_uget_borrowed(v_as_3810_, v_i_3811_);
v___x_3815_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(v___x_3814_);
if (v___x_3815_ == 0)
{
size_t v___x_3816_; size_t v___x_3817_; 
v___x_3816_ = ((size_t)1ULL);
v___x_3817_ = lean_usize_add(v_i_3811_, v___x_3816_);
v_i_3811_ = v___x_3817_;
goto _start;
}
else
{
return v___x_3815_;
}
}
else
{
uint8_t v___x_3819_; 
v___x_3819_ = 0;
return v___x_3819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3820_, lean_object* v_i_3821_, lean_object* v_stop_3822_){
_start:
{
size_t v_i_boxed_3823_; size_t v_stop_boxed_3824_; uint8_t v_res_3825_; lean_object* v_r_3826_; 
v_i_boxed_3823_ = lean_unbox_usize(v_i_3821_);
lean_dec(v_i_3821_);
v_stop_boxed_3824_ = lean_unbox_usize(v_stop_3822_);
lean_dec(v_stop_3822_);
v_res_3825_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(v_as_3820_, v_i_boxed_3823_, v_stop_boxed_3824_);
lean_dec_ref(v_as_3820_);
v_r_3826_ = lean_box(v_res_3825_);
return v_r_3826_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0___boxed(lean_object* v_x_3827_){
_start:
{
uint8_t v_res_3828_; lean_object* v_r_3829_; 
v_res_3828_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(v_x_3827_);
lean_dec_ref(v_x_3827_);
v_r_3829_ = lean_box(v_res_3828_);
return v_r_3829_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(lean_object* v_t_3830_){
_start:
{
lean_object* v_root_3831_; lean_object* v_tail_3832_; uint8_t v___x_3833_; 
v_root_3831_ = lean_ctor_get(v_t_3830_, 0);
v_tail_3832_ = lean_ctor_get(v_t_3830_, 1);
v___x_3833_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(v_root_3831_);
if (v___x_3833_ == 0)
{
lean_object* v___x_3834_; lean_object* v___x_3835_; uint8_t v___x_3836_; 
v___x_3834_ = lean_unsigned_to_nat(0u);
v___x_3835_ = lean_array_get_size(v_tail_3832_);
v___x_3836_ = lean_nat_dec_lt(v___x_3834_, v___x_3835_);
if (v___x_3836_ == 0)
{
return v___x_3836_;
}
else
{
size_t v___x_3837_; size_t v___x_3838_; uint8_t v___x_3839_; 
v___x_3837_ = ((size_t)0ULL);
v___x_3838_ = lean_usize_of_nat(v___x_3835_);
v___x_3839_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(v_tail_3832_, v___x_3837_, v___x_3838_);
return v___x_3839_;
}
}
else
{
return v___x_3833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0___boxed(lean_object* v_t_3840_){
_start:
{
uint8_t v_res_3841_; lean_object* v_r_3842_; 
v_res_3841_ = l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(v_t_3840_);
lean_dec_ref(v_t_3840_);
v_r_3842_ = lean_box(v_res_3841_);
return v_r_3842_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__0(void){
_start:
{
lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; 
v___x_3843_ = lean_box(0);
v___x_3844_ = lean_unsigned_to_nat(16u);
v___x_3845_ = lean_mk_array(v___x_3844_, v___x_3843_);
return v___x_3845_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__1(void){
_start:
{
lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; 
v___x_3846_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__0);
v___x_3847_ = lean_unsigned_to_nat(0u);
v___x_3848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3848_, 0, v___x_3847_);
lean_ctor_set(v___x_3848_, 1, v___x_3846_);
return v___x_3848_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__3(void){
_start:
{
lean_object* v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; 
v___x_3851_ = lean_unsigned_to_nat(1u);
v___x_3852_ = ((lean_object*)(l_Lean_Meta_Closure_mkValueTypeClosure___closed__2));
v___x_3853_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__1);
v___x_3854_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3853_);
lean_ctor_set(v___x_3854_, 1, v___x_3853_);
lean_ctor_set(v___x_3854_, 2, v___x_3852_);
lean_ctor_set(v___x_3854_, 3, v___x_3851_);
lean_ctor_set(v___x_3854_, 4, v___x_3852_);
lean_ctor_set(v___x_3854_, 5, v___x_3852_);
lean_ctor_set(v___x_3854_, 6, v___x_3852_);
lean_ctor_set(v___x_3854_, 7, v___x_3852_);
lean_ctor_set(v___x_3854_, 8, v___x_3851_);
lean_ctor_set(v___x_3854_, 9, v___x_3852_);
lean_ctor_set(v___x_3854_, 10, v___x_3852_);
lean_ctor_set(v___x_3854_, 11, v___x_3852_);
return v___x_3854_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__6(void){
_start:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; 
v___x_3857_ = ((lean_object*)(l_Lean_Meta_Closure_mkValueTypeClosure___closed__5));
v___x_3858_ = lean_unsigned_to_nat(2u);
v___x_3859_ = lean_unsigned_to_nat(424u);
v___x_3860_ = ((lean_object*)(l_Lean_Meta_Closure_mkValueTypeClosure___closed__4));
v___x_3861_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3862_ = l_mkPanicMessageWithDecl(v___x_3861_, v___x_3860_, v___x_3859_, v___x_3858_, v___x_3857_);
return v___x_3862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Closure_mkValueTypeClosure(lean_object* v_type_3863_, lean_object* v_value_3864_, uint8_t v_zetaDelta_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_){
_start:
{
lean_object* v_lctx_3871_; lean_object* v_decls_3872_; uint8_t v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___y_3877_; uint8_t v___y_3878_; 
v_lctx_3871_ = lean_ctor_get(v_a_3866_, 2);
v_decls_3872_ = lean_ctor_get(v_lctx_3871_, 1);
v___x_3873_ = l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(v_decls_3872_);
v___x_3874_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3874_, 0, v_zetaDelta_3865_);
lean_ctor_set_uint8(v___x_3874_, 1, v___x_3873_);
v___x_3875_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__3, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__3_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__3);
v___x_3876_ = lean_st_mk_ref(v___x_3875_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosureAux(v_type_3863_, v_value_3864_, v___x_3874_, v___x_3876_, v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_);
v___y_3877_ = _res.v0;
v___y_3878_ = _res.v1;
}
lean_dec_ref_known(v___x_3874_, 0);
if (v___y_3878_ == 0)
{
lean_object* v___x_3879_; lean_object* v_fst_3880_; lean_object* v_snd_3881_; lean_object* v_levelParams_3882_; lean_object* v_levelArgs_3883_; lean_object* v_newLocalDecls_3884_; lean_object* v_newLocalDeclsForMVars_3885_; lean_object* v_newLetDecls_3886_; lean_object* v_exprMVarArgs_3887_; lean_object* v_exprFVarArgs_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___y_3891_; uint8_t v___y_3892_; 
v___x_3879_ = lean_st_ref_get(v___x_3876_);
lean_dec(v___x_3876_);
v_fst_3880_ = lean_ctor_get(v___y_3877_, 0);
lean_inc(v_fst_3880_);
v_snd_3881_ = lean_ctor_get(v___y_3877_, 1);
lean_inc(v_snd_3881_);
lean_dec(v___y_3877_);
v_levelParams_3882_ = lean_ctor_get(v___x_3879_, 2);
lean_inc_ref(v_levelParams_3882_);
v_levelArgs_3883_ = lean_ctor_get(v___x_3879_, 4);
lean_inc_ref(v_levelArgs_3883_);
v_newLocalDecls_3884_ = lean_ctor_get(v___x_3879_, 5);
lean_inc_ref(v_newLocalDecls_3884_);
v_newLocalDeclsForMVars_3885_ = lean_ctor_get(v___x_3879_, 6);
lean_inc_ref(v_newLocalDeclsForMVars_3885_);
v_newLetDecls_3886_ = lean_ctor_get(v___x_3879_, 7);
lean_inc_ref(v_newLetDecls_3886_);
v_exprMVarArgs_3887_ = lean_ctor_get(v___x_3879_, 9);
lean_inc_ref(v_exprMVarArgs_3887_);
v_exprFVarArgs_3888_ = lean_ctor_get(v___x_3879_, 10);
lean_inc_ref(v_exprFVarArgs_3888_);
lean_dec(v___x_3879_);
v___x_3889_ = l_Array_reverse___redArg(v_newLocalDecls_3884_);
v___x_3890_ = l_Array_reverse___redArg(v_exprFVarArgs_3888_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(v___x_3889_, v___x_3890_, v_newLocalDeclsForMVars_3885_, v_exprMVarArgs_3887_, v_a_3868_, v_a_3869_);
v___y_3891_ = _res.v0;
v___y_3892_ = _res.v1;
}
lean_dec_ref(v_newLocalDeclsForMVars_3885_);
if (v___y_3892_ == 0)
{
lean_object* v_fst_3893_; lean_object* v_snd_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; uint8_t v___x_3900_; 
v_fst_3893_ = lean_ctor_get(v___y_3891_, 0);
lean_inc_n(v_fst_3893_, 2);
v_snd_3894_ = lean_ctor_get(v___y_3891_, 1);
lean_inc(v_snd_3894_);
lean_dec(v___y_3891_);
v___x_3895_ = l_Array_reverse___redArg(v_newLetDecls_3886_);
lean_inc_ref(v___x_3895_);
v___x_3896_ = l_Lean_Meta_Closure_mkForall(v___x_3895_, v_fst_3880_);
lean_dec(v_fst_3880_);
v___x_3897_ = l_Lean_Meta_Closure_mkForall(v_fst_3893_, v___x_3896_);
lean_dec_ref(v___x_3896_);
v___x_3898_ = l_Lean_Meta_Closure_mkLambda(v___x_3895_, v_snd_3881_);
lean_dec(v_snd_3881_);
v___x_3899_ = l_Lean_Meta_Closure_mkLambda(v_fst_3893_, v___x_3898_);
lean_dec_ref(v___x_3898_);
v___x_3900_ = l_Lean_Expr_hasFVar(v___x_3899_);
if (v___x_3900_ == 0)
{
lean_object* v___x_3901_; uint8_t v_tag_3902_; 
v___x_3901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3901_, 0, v_levelParams_3882_);
lean_ctor_set(v___x_3901_, 1, v___x_3897_);
lean_ctor_set(v___x_3901_, 2, v___x_3899_);
lean_ctor_set(v___x_3901_, 3, v_levelArgs_3883_);
lean_ctor_set(v___x_3901_, 4, v_snd_3894_);
v_tag_3902_ = 0;
struct lean_results_1 _res = {v___x_3901_, v_tag_3902_};
return _res;
}
else
{
lean_object* v___x_3903_; 
lean_dec_ref(v___x_3899_);
lean_dec_ref(v___x_3897_);
lean_dec(v_snd_3894_);
lean_dec_ref(v_levelArgs_3883_);
lean_dec_ref(v_levelParams_3882_);
v___x_3903_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__6, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__6_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__6);
return l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(v___x_3903_, v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_);
}
}
else
{
uint8_t v_tag_3906_; 
lean_dec_ref(v_newLetDecls_3886_);
lean_dec_ref(v_levelArgs_3883_);
lean_dec_ref(v_levelParams_3882_);
lean_dec(v_snd_3881_);
lean_dec(v_fst_3880_);
v_tag_3906_ = 1;
struct lean_results_1 _res = {v___y_3891_, v_tag_3906_};
return _res;
}
}
else
{
uint8_t v_tag_3907_; 
lean_dec(v___x_3876_);
v_tag_3907_ = 1;
struct lean_results_1 _res = {v___y_3877_, v_tag_3907_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___boxed(lean_object* v_type_3908_, lean_object* v_value_3909_, lean_object* v_zetaDelta_3910_, lean_object* v_a_3911_, lean_object* v_a_3912_, lean_object* v_a_3913_, lean_object* v_a_3914_, lean_object* v_a_3915_){
_start:
{
uint8_t v_zetaDelta_boxed_3916_; lean_object* v_res_3917_; 
v_zetaDelta_boxed_3916_ = lean_unbox(v_zetaDelta_3910_);
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosure(v_type_3908_, v_value_3909_, v_zetaDelta_boxed_3916_, v_a_3911_, v_a_3912_, v_a_3913_, v_a_3914_);
v_res_3917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3917_, 0, _res.v0);
}
lean_dec(v_a_3914_);
lean_dec_ref(v_a_3913_);
lean_dec(v_a_3912_);
lean_dec_ref(v_a_3911_);
return v_res_3917_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(lean_object* v_name_3918_, lean_object* v_levelParams_3919_, lean_object* v_type_3920_, lean_object* v_value_3921_, lean_object* v_hints_3922_, lean_object* v___y_3923_){
_start:
{
lean_object* v___x_3925_; uint8_t v___y_3927_; lean_object* v_env_3935_; uint8_t v___x_3936_; 
v___x_3925_ = lean_st_ref_get(v___y_3923_);
v_env_3935_ = lean_ctor_get(v___x_3925_, 0);
lean_inc_ref_n(v_env_3935_, 2);
lean_dec(v___x_3925_);
v___x_3936_ = l_Lean_Environment_hasUnsafe(v_env_3935_, v_type_3920_);
if (v___x_3936_ == 0)
{
uint8_t v___x_3937_; 
v___x_3937_ = l_Lean_Environment_hasUnsafe(v_env_3935_, v_value_3921_);
if (v___x_3937_ == 0)
{
uint8_t v___x_3938_; 
v___x_3938_ = 1;
v___y_3927_ = v___x_3938_;
goto v___jp_3926_;
}
else
{
goto v___jp_3933_;
}
}
else
{
lean_dec_ref(v_env_3935_);
goto v___jp_3933_;
}
v___jp_3926_:
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; uint8_t v_tag_3932_; 
lean_inc(v_name_3918_);
v___x_3928_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3928_, 0, v_name_3918_);
lean_ctor_set(v___x_3928_, 1, v_levelParams_3919_);
lean_ctor_set(v___x_3928_, 2, v_type_3920_);
v___x_3929_ = lean_box(0);
v___x_3930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3930_, 0, v_name_3918_);
lean_ctor_set(v___x_3930_, 1, v___x_3929_);
v___x_3931_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3931_, 0, v___x_3928_);
lean_ctor_set(v___x_3931_, 1, v_value_3921_);
lean_ctor_set(v___x_3931_, 2, v_hints_3922_);
lean_ctor_set(v___x_3931_, 3, v___x_3930_);
lean_ctor_set_uint8(v___x_3931_, sizeof(void*)*4, v___y_3927_);
v_tag_3932_ = 0;
struct lean_results_1 _res = {v___x_3931_, v_tag_3932_};
return _res;
}
v___jp_3933_:
{
uint8_t v___x_3934_; 
v___x_3934_ = 0;
v___y_3927_ = v___x_3934_;
goto v___jp_3926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg___boxed(lean_object* v_name_3939_, lean_object* v_levelParams_3940_, lean_object* v_type_3941_, lean_object* v_value_3942_, lean_object* v_hints_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_){
_start:
{
lean_object* v_res_3946_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(v_name_3939_, v_levelParams_3940_, v_type_3941_, v_value_3942_, v_hints_3943_, v___y_3944_);
v_res_3946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3946_, 0, _res.v0);
}
lean_dec(v___y_3944_);
return v_res_3946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0(lean_object* v_name_3947_, lean_object* v_levelParams_3948_, lean_object* v_type_3949_, lean_object* v_value_3950_, lean_object* v_hints_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_, lean_object* v___y_3955_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(v_name_3947_, v_levelParams_3948_, v_type_3949_, v_value_3950_, v_hints_3951_, v___y_3955_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___boxed(lean_object* v_name_3959_, lean_object* v_levelParams_3960_, lean_object* v_type_3961_, lean_object* v_value_3962_, lean_object* v_hints_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_){
_start:
{
lean_object* v_res_3969_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0(v_name_3959_, v_levelParams_3960_, v_type_3961_, v_value_3962_, v_hints_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_);
v_res_3969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3969_, 0, _res.v0);
}
lean_dec(v___y_3967_);
lean_dec_ref(v___y_3966_);
lean_dec(v___y_3965_);
lean_dec_ref(v___y_3964_);
return v_res_3969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxDefinition(lean_object* v_name_3970_, lean_object* v_type_3971_, lean_object* v_value_3972_, uint8_t v_zetaDelta_3973_, uint8_t v_compile_3974_, uint8_t v_logCompileErrors_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_){
_start:
{
lean_object* v___y_3981_; uint8_t v___y_3982_; 
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosure(v_type_3971_, v_value_3972_, v_zetaDelta_3973_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
v___y_3981_ = _res.v0;
v___y_3982_ = _res.v1;
}
if (v___y_3982_ == 0)
{
lean_object* v___x_3990_; lean_object* v_env_3991_; lean_object* v_levelParams_3992_; lean_object* v_type_3993_; lean_object* v_value_3994_; uint32_t v___x_3995_; uint32_t v___x_3996_; uint32_t v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___y_4000_; uint8_t v___y_4001_; lean_object* v___x_4002_; uint8_t v___x_4003_; lean_object* v___y_4004_; uint8_t v___y_4005_; 
v___x_3990_ = lean_st_ref_get(v_a_3979_);
v_env_3991_ = lean_ctor_get(v___x_3990_, 0);
lean_inc_ref(v_env_3991_);
lean_dec(v___x_3990_);
v_levelParams_3992_ = lean_ctor_get(v___y_3981_, 0);
v_type_3993_ = lean_ctor_get(v___y_3981_, 1);
v_value_3994_ = lean_ctor_get(v___y_3981_, 2);
lean_inc_ref_n(v_value_3994_, 2);
v___x_3995_ = l_Lean_getMaxHeight(v_env_3991_, v_value_3994_);
v___x_3996_ = 1;
v___x_3997_ = lean_uint32_add(v___x_3995_, v___x_3996_);
v___x_3998_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_3998_, 0, v___x_3997_);
lean_inc_ref(v_levelParams_3992_);
v___x_3999_ = lean_array_to_list(v_levelParams_3992_);
lean_inc_ref(v_type_3993_);
lean_inc(v_name_3970_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(v_name_3970_, v___x_3999_, v_type_3993_, v_value_3994_, v___x_3998_, v_a_3979_);
v___y_4000_ = _res.v0;
v___y_4001_ = _res.v1;
}
v___x_4002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4002_, 0, v___y_4000_);
v___x_4003_ = 0;
lean_inc_ref(v___x_4002_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_4002_, v___x_4003_, v_a_3978_, v_a_3979_);
v___y_4004_ = _res.v0;
v___y_4005_ = _res.v1;
}
if (v___y_4005_ == 0)
{
lean_dec(v___y_4004_);
if (v_compile_3974_ == 0)
{
lean_dec_ref_known(v___x_4002_, 1);
goto v___jp_3983_;
}
else
{
lean_object* v___y_4006_; uint8_t v___y_4007_; 
{
struct lean_results_1 _res = l_Lean_compileDecl(v___x_4002_, v_logCompileErrors_3975_, v_a_3978_, v_a_3979_);
v___y_4006_ = _res.v0;
v___y_4007_ = _res.v1;
}
if (v___y_4007_ == 0)
{
lean_dec(v___y_4006_);
goto v___jp_3983_;
}
else
{
uint8_t v_tag_4008_; 
lean_dec(v___y_3981_);
lean_dec(v_name_3970_);
v_tag_4008_ = 1;
struct lean_results_1 _res = {v___y_4006_, v_tag_4008_};
return _res;
}
}
}
else
{
uint8_t v_tag_4009_; 
lean_dec_ref_known(v___x_4002_, 1);
lean_dec(v___y_3981_);
lean_dec(v_name_3970_);
v_tag_4009_ = 1;
struct lean_results_1 _res = {v___y_4004_, v_tag_4009_};
return _res;
}
v___jp_3983_:
{
lean_object* v_levelArgs_3984_; lean_object* v_exprArgs_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; uint8_t v_tag_3989_; 
v_levelArgs_3984_ = lean_ctor_get(v___y_3981_, 3);
lean_inc_ref(v_levelArgs_3984_);
v_exprArgs_3985_ = lean_ctor_get(v___y_3981_, 4);
lean_inc_ref(v_exprArgs_3985_);
lean_dec(v___y_3981_);
v___x_3986_ = lean_array_to_list(v_levelArgs_3984_);
v___x_3987_ = l_Lean_mkConst(v_name_3970_, v___x_3986_);
v___x_3988_ = l_Lean_mkAppN(v___x_3987_, v_exprArgs_3985_);
lean_dec_ref(v_exprArgs_3985_);
v_tag_3989_ = 0;
struct lean_results_1 _res = {v___x_3988_, v_tag_3989_};
return _res;
}
}
else
{
uint8_t v_tag_4010_; 
lean_dec(v_name_3970_);
v_tag_4010_ = 1;
struct lean_results_1 _res = {v___y_3981_, v_tag_4010_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinition___boxed(lean_object* v_name_4011_, lean_object* v_type_4012_, lean_object* v_value_4013_, lean_object* v_zetaDelta_4014_, lean_object* v_compile_4015_, lean_object* v_logCompileErrors_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_){
_start:
{
uint8_t v_zetaDelta_boxed_4022_; uint8_t v_compile_boxed_4023_; uint8_t v_logCompileErrors_boxed_4024_; lean_object* v_res_4025_; 
v_zetaDelta_boxed_4022_ = lean_unbox(v_zetaDelta_4014_);
v_compile_boxed_4023_ = lean_unbox(v_compile_4015_);
v_logCompileErrors_boxed_4024_ = lean_unbox(v_logCompileErrors_4016_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxDefinition(v_name_4011_, v_type_4012_, v_value_4013_, v_zetaDelta_boxed_4022_, v_compile_boxed_4023_, v_logCompileErrors_boxed_4024_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_);
v_res_4025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4025_, 0, _res.v0);
}
lean_dec(v_a_4020_);
lean_dec_ref(v_a_4019_);
lean_dec(v_a_4018_);
lean_dec_ref(v_a_4017_);
return v_res_4025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxDefinitionFor(lean_object* v_name_4026_, lean_object* v_value_4027_, uint8_t v_zetaDelta_4028_, uint8_t v_compile_4029_, uint8_t v_logCompileErrors_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_){
_start:
{
lean_object* v___x_4036_; 
lean_inc_ref(v_value_4027_);
v___x_4036_ = lean_infer_type(v_value_4027_, v_a_4031_, v_a_4032_, v_a_4033_, v_a_4034_);
if (lean_ptr_tag(v___x_4036_) == 0)
{
lean_object* v_a_4037_; lean_object* v___x_4038_; 
v_a_4037_ = lean_ctor_get(v___x_4036_, 0);
lean_inc(v_a_4037_);
lean_dec_ref_known(v___x_4036_, 1);
v___x_4038_ = l_Lean_Expr_headBeta(v_a_4037_);
lean_dec(v_a_4037_);
return l_Lean_Meta_mkAuxDefinition(v_name_4026_, v___x_4038_, v_value_4027_, v_zetaDelta_4028_, v_compile_4029_, v_logCompileErrors_4030_, v_a_4031_, v_a_4032_, v_a_4033_, v_a_4034_);
}
else
{
lean_dec_ref(v_value_4027_);
lean_dec(v_name_4026_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4036_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4036_);
lean_dec_ref(v___x_4036_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinitionFor___boxed(lean_object* v_name_4041_, lean_object* v_value_4042_, lean_object* v_zetaDelta_4043_, lean_object* v_compile_4044_, lean_object* v_logCompileErrors_4045_, lean_object* v_a_4046_, lean_object* v_a_4047_, lean_object* v_a_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_){
_start:
{
uint8_t v_zetaDelta_boxed_4051_; uint8_t v_compile_boxed_4052_; uint8_t v_logCompileErrors_boxed_4053_; lean_object* v_res_4054_; 
v_zetaDelta_boxed_4051_ = lean_unbox(v_zetaDelta_4043_);
v_compile_boxed_4052_ = lean_unbox(v_compile_4044_);
v_logCompileErrors_boxed_4053_ = lean_unbox(v_logCompileErrors_4045_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxDefinitionFor(v_name_4041_, v_value_4042_, v_zetaDelta_boxed_4051_, v_compile_boxed_4052_, v_logCompileErrors_boxed_4053_, v_a_4046_, v_a_4047_, v_a_4048_, v_a_4049_);
v_res_4054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4054_, 0, _res.v0);
}
lean_dec(v_a_4049_);
lean_dec_ref(v_a_4048_);
lean_dec(v_a_4047_);
lean_dec_ref(v_a_4046_);
return v_res_4054_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4055_ = lean_unsigned_to_nat(32u);
v___x_4056_ = lean_mk_empty_array_with_capacity(v___x_4055_);
v___x_4057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4057_, 0, v___x_4056_);
return v___x_4057_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; 
v___x_4058_ = ((size_t)5ULL);
v___x_4059_ = lean_unsigned_to_nat(0u);
v___x_4060_ = lean_unsigned_to_nat(32u);
v___x_4061_ = lean_mk_empty_array_with_capacity(v___x_4060_);
v___x_4062_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0);
v___x_4063_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4063_, 0, v___x_4062_);
lean_ctor_set(v___x_4063_, 1, v___x_4061_);
lean_ctor_set(v___x_4063_, 2, v___x_4059_);
lean_ctor_set(v___x_4063_, 3, v___x_4059_);
lean_ctor_set_usize(v___x_4063_, 4, v___x_4058_);
return v___x_4063_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(lean_object* v___y_4064_){
_start:
{
lean_object* v___x_4066_; lean_object* v_traceState_4067_; lean_object* v_traces_4068_; lean_object* v___x_4069_; lean_object* v_traceState_4070_; lean_object* v_env_4071_; lean_object* v_nextMacroScope_4072_; lean_object* v_ngen_4073_; lean_object* v_auxDeclNGen_4074_; lean_object* v_cache_4075_; lean_object* v_recordedDeps_4076_; lean_object* v_messages_4077_; lean_object* v_infoState_4078_; lean_object* v_snapshotTasks_4079_; lean_object* v___x_4081_; uint8_t v_isShared_4082_; uint8_t v_isSharedCheck_4098_; 
v___x_4066_ = lean_st_ref_get(v___y_4064_);
v_traceState_4067_ = lean_ctor_get(v___x_4066_, 4);
lean_inc_ref(v_traceState_4067_);
lean_dec(v___x_4066_);
v_traces_4068_ = lean_ctor_get(v_traceState_4067_, 0);
lean_inc_ref(v_traces_4068_);
lean_dec_ref(v_traceState_4067_);
v___x_4069_ = lean_st_ref_take(v___y_4064_);
v_traceState_4070_ = lean_ctor_get(v___x_4069_, 4);
v_env_4071_ = lean_ctor_get(v___x_4069_, 0);
v_nextMacroScope_4072_ = lean_ctor_get(v___x_4069_, 1);
v_ngen_4073_ = lean_ctor_get(v___x_4069_, 2);
v_auxDeclNGen_4074_ = lean_ctor_get(v___x_4069_, 3);
v_cache_4075_ = lean_ctor_get(v___x_4069_, 5);
v_recordedDeps_4076_ = lean_ctor_get(v___x_4069_, 6);
v_messages_4077_ = lean_ctor_get(v___x_4069_, 7);
v_infoState_4078_ = lean_ctor_get(v___x_4069_, 8);
v_snapshotTasks_4079_ = lean_ctor_get(v___x_4069_, 9);
v_isSharedCheck_4098_ = !lean_is_exclusive(v___x_4069_);
if (v_isSharedCheck_4098_ == 0)
{
v___x_4081_ = v___x_4069_;
v_isShared_4082_ = v_isSharedCheck_4098_;
goto v_resetjp_4080_;
}
else
{
lean_inc(v_snapshotTasks_4079_);
lean_inc(v_infoState_4078_);
lean_inc(v_messages_4077_);
lean_inc(v_recordedDeps_4076_);
lean_inc(v_cache_4075_);
lean_inc(v_traceState_4070_);
lean_inc(v_auxDeclNGen_4074_);
lean_inc(v_ngen_4073_);
lean_inc(v_nextMacroScope_4072_);
lean_inc(v_env_4071_);
lean_dec(v___x_4069_);
v___x_4081_ = lean_box(0);
v_isShared_4082_ = v_isSharedCheck_4098_;
goto v_resetjp_4080_;
}
v_resetjp_4080_:
{
uint64_t v_tid_4083_; lean_object* v___x_4085_; uint8_t v_isShared_4086_; uint8_t v_isSharedCheck_4096_; 
v_tid_4083_ = lean_ctor_get_uint64(v_traceState_4070_, sizeof(void*)*1);
v_isSharedCheck_4096_ = !lean_is_exclusive(v_traceState_4070_);
if (v_isSharedCheck_4096_ == 0)
{
lean_object* v_unused_4097_; 
v_unused_4097_ = lean_ctor_get(v_traceState_4070_, 0);
lean_dec(v_unused_4097_);
v___x_4085_ = v_traceState_4070_;
v_isShared_4086_ = v_isSharedCheck_4096_;
goto v_resetjp_4084_;
}
else
{
lean_dec(v_traceState_4070_);
v___x_4085_ = lean_box(0);
v_isShared_4086_ = v_isSharedCheck_4096_;
goto v_resetjp_4084_;
}
v_resetjp_4084_:
{
lean_object* v___x_4087_; lean_object* v___x_4089_; 
v___x_4087_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1);
if (v_isShared_4086_ == 0)
{
lean_ctor_set(v___x_4085_, 0, v___x_4087_);
v___x_4089_ = v___x_4085_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v___x_4087_);
lean_ctor_set_uint64(v_reuseFailAlloc_4095_, sizeof(void*)*1, v_tid_4083_);
v___x_4089_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
lean_object* v___x_4091_; 
if (v_isShared_4082_ == 0)
{
lean_ctor_set(v___x_4081_, 4, v___x_4089_);
v___x_4091_ = v___x_4081_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4094_; 
v_reuseFailAlloc_4094_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4094_, 0, v_env_4071_);
lean_ctor_set(v_reuseFailAlloc_4094_, 1, v_nextMacroScope_4072_);
lean_ctor_set(v_reuseFailAlloc_4094_, 2, v_ngen_4073_);
lean_ctor_set(v_reuseFailAlloc_4094_, 3, v_auxDeclNGen_4074_);
lean_ctor_set(v_reuseFailAlloc_4094_, 4, v___x_4089_);
lean_ctor_set(v_reuseFailAlloc_4094_, 5, v_cache_4075_);
lean_ctor_set(v_reuseFailAlloc_4094_, 6, v_recordedDeps_4076_);
lean_ctor_set(v_reuseFailAlloc_4094_, 7, v_messages_4077_);
lean_ctor_set(v_reuseFailAlloc_4094_, 8, v_infoState_4078_);
lean_ctor_set(v_reuseFailAlloc_4094_, 9, v_snapshotTasks_4079_);
v___x_4091_ = v_reuseFailAlloc_4094_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
lean_object* v___x_4092_; uint8_t v_tag_4093_; 
v___x_4092_ = lean_st_ref_put(v___y_4064_, v___x_4091_);
v_tag_4093_ = 0;
struct lean_results_1 _res = {v_traces_4068_, v_tag_4093_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___boxed(lean_object* v___y_4099_, lean_object* v___y_4100_){
_start:
{
lean_object* v_res_4101_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(v___y_4099_);
v_res_4101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4101_, 0, _res.v0);
}
lean_dec(v___y_4099_);
return v_res_4101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0(lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(v___y_4105_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___boxed(lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_){
_start:
{
lean_object* v_res_4114_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0(v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_);
v_res_4114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4114_, 0, _res.v0);
}
lean_dec(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec(v___y_4110_);
lean_dec_ref(v___y_4109_);
return v_res_4114_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(lean_object* v_opts_4115_, lean_object* v_opt_4116_){
_start:
{
lean_object* v_name_4117_; lean_object* v_defValue_4118_; lean_object* v_map_4119_; lean_object* v___x_4120_; 
v_name_4117_ = lean_ctor_get(v_opt_4116_, 0);
v_defValue_4118_ = lean_ctor_get(v_opt_4116_, 1);
v_map_4119_ = lean_ctor_get(v_opts_4115_, 0);
v___x_4120_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4119_, v_name_4117_);
if (!lean_is_scalar(v___x_4120_))
{
lean_object* v_val_4122_; 
v_val_4122_ = lean_ctor_get(v___x_4120_, 0);
lean_inc(v_val_4122_);
lean_dec_ref_known(v___x_4120_, 1);
if (lean_obj_tag(v_val_4122_) == 1)
{
uint8_t v_v_4123_; 
v_v_4123_ = lean_ctor_get_uint8(v_val_4122_, 0);
lean_dec_ref_known(v_val_4122_, 0);
return v_v_4123_;
}
else
{
uint8_t v___x_4124_; 
lean_dec(v_val_4122_);
v___x_4124_ = lean_unbox(v_defValue_4118_);
return v___x_4124_;
}
}
else
{
uint8_t v___x_4121_; 
v___x_4121_ = lean_unbox(v_defValue_4118_);
return v___x_4121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1___boxed(lean_object* v_opts_4125_, lean_object* v_opt_4126_){
_start:
{
uint8_t v_res_4127_; lean_object* v_r_4128_; 
v_res_4127_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_opts_4125_, v_opt_4126_);
lean_dec_ref(v_opt_4126_);
lean_dec_ref(v_opts_4125_);
v_r_4128_ = lean_box(v_res_4127_);
return v_r_4128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(lean_object* v_category_4129_, lean_object* v_opts_4130_, lean_object* v_act_4131_, lean_object* v_decl_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_){
_start:
{
lean_object* v___x_4138_; 
lean_inc(v___y_4136_);
lean_inc_ref(v___y_4135_);
lean_inc(v___y_4134_);
lean_inc_ref(v___y_4133_);
v___x_4138_ = lean_apply_4(v_act_4131_, v___y_4133_, v___y_4134_, v___y_4135_, v___y_4136_);
return l_Lean_profileitIOUnsafe___redArg(v_category_4129_, v_opts_4130_, v___x_4138_, v_decl_4132_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg___boxed(lean_object* v_category_4141_, lean_object* v_opts_4142_, lean_object* v_act_4143_, lean_object* v_decl_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_){
_start:
{
lean_object* v_res_4150_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(v_category_4141_, v_opts_4142_, v_act_4143_, v_decl_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_);
v_res_4150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4150_, 0, _res.v0);
}
lean_dec(v___y_4148_);
lean_dec_ref(v___y_4147_);
lean_dec(v___y_4146_);
lean_dec_ref(v___y_4145_);
lean_dec_ref(v_opts_4142_);
lean_dec_ref(v_category_4141_);
return v_res_4150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3(lean_object* v_00_u03b1_4151_, lean_object* v_category_4152_, lean_object* v_opts_4153_, lean_object* v_act_4154_, lean_object* v_decl_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_){
_start:
{
return l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(v_category_4152_, v_opts_4153_, v_act_4154_, v_decl_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___boxed(lean_object* v_00_u03b1_4163_, lean_object* v_category_4164_, lean_object* v_opts_4165_, lean_object* v_act_4166_, lean_object* v_decl_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_, lean_object* v___y_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_){
_start:
{
lean_object* v_res_4173_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3(v_00_u03b1_4163_, v_category_4164_, v_opts_4165_, v_act_4166_, v_decl_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_);
v_res_4173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4173_, 0, _res.v0);
}
lean_dec(v___y_4171_);
lean_dec_ref(v___y_4170_);
lean_dec(v___y_4169_);
lean_dec_ref(v___y_4168_);
lean_dec_ref(v_opts_4165_);
lean_dec_ref(v_category_4164_);
return v_res_4173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxTheorem___lam__0(lean_object* v___x_4174_, lean_object* v_x_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_){
_start:
{
lean_object* v___x_4181_; uint8_t v_tag_4182_; 
v___x_4181_ = l_Lean_stringToMessageData(v___x_4174_);
v_tag_4182_ = 0;
struct lean_results_1 _res = {v___x_4181_, v_tag_4182_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__0___boxed(lean_object* v___x_4183_, lean_object* v_x_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_){
_start:
{
lean_object* v_res_4190_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem___lam__0(v___x_4183_, v_x_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_);
v_res_4190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4190_, 0, _res.v0);
}
lean_dec(v___y_4188_);
lean_dec_ref(v___y_4187_);
lean_dec(v___y_4186_);
lean_dec_ref(v___y_4185_);
lean_dec_ref(v_x_4184_);
return v_res_4190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(lean_object* v_opts_4191_, lean_object* v_opt_4192_){
_start:
{
lean_object* v_name_4193_; lean_object* v_defValue_4194_; lean_object* v_map_4195_; lean_object* v___x_4196_; 
v_name_4193_ = lean_ctor_get(v_opt_4192_, 0);
v_defValue_4194_ = lean_ctor_get(v_opt_4192_, 1);
v_map_4195_ = lean_ctor_get(v_opts_4191_, 0);
v___x_4196_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4195_, v_name_4193_);
if (!lean_is_scalar(v___x_4196_))
{
lean_object* v_val_4197_; 
v_val_4197_ = lean_ctor_get(v___x_4196_, 0);
lean_inc(v_val_4197_);
lean_dec_ref_known(v___x_4196_, 1);
if (lean_obj_tag(v_val_4197_) == 3)
{
lean_object* v_v_4198_; 
v_v_4198_ = lean_ctor_get(v_val_4197_, 0);
lean_inc(v_v_4198_);
lean_dec_ref_known(v_val_4197_, 1);
return v_v_4198_;
}
else
{
lean_dec(v_val_4197_);
lean_inc(v_defValue_4194_);
return v_defValue_4194_;
}
}
else
{
lean_inc(v_defValue_4194_);
return v_defValue_4194_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5___boxed(lean_object* v_opts_4199_, lean_object* v_opt_4200_){
_start:
{
lean_object* v_res_4201_; 
v_res_4201_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(v_opts_4199_, v_opt_4200_);
lean_dec_ref(v_opt_4200_);
lean_dec_ref(v_opts_4199_);
return v_res_4201_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(lean_object* v_x_4202_){
_start:
{
if (lean_ptr_tag(v_x_4202_) == 0)
{
lean_object* v_a_4204_; uint8_t v_tag_4205_; 
v_a_4204_ = lean_ctor_get(v_x_4202_, 0);
v_tag_4205_ = 1;
lean_inc(v_a_4204_);
struct lean_results_1 _res = {v_a_4204_, v_tag_4205_};
return _res;
}
else
{
lean_object* v_a_4206_; uint8_t v_tag_4207_; 
v_a_4206_ = lean_ctor_get(v_x_4202_, 0);
v_tag_4207_ = 0;
lean_inc(v_a_4206_);
struct lean_results_1 _res = {v_a_4206_, v_tag_4207_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg___boxed(lean_object* v_x_4208_, lean_object* v___y_4209_){
_start:
{
lean_object* v_res_4210_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_x_4208_);
v_res_4210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4210_, 0, _res.v0);
}
lean_dec_ref(v_x_4208_);
return v_res_4210_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(lean_object* v_e_4211_){
_start:
{
if (lean_ptr_tag(v_e_4211_) == 0)
{
uint8_t v___x_4212_; 
v___x_4212_ = 2;
return v___x_4212_;
}
else
{
uint8_t v___x_4213_; 
v___x_4213_ = 0;
return v___x_4213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4___boxed(lean_object* v_e_4214_){
_start:
{
uint8_t v_res_4215_; lean_object* v_r_4216_; 
v_res_4215_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(v_e_4214_);
lean_dec_ref(v_e_4214_);
v_r_4216_ = lean_box(v_res_4215_);
return v_r_4216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(lean_object* v_msgData_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_){
_start:
{
lean_object* v___x_4223_; lean_object* v_env_4224_; uint8_t v___x_4225_; lean_object* v_env_4226_; lean_object* v___x_4227_; lean_object* v_toCold_4228_; lean_object* v_mctx_4229_; lean_object* v_lctx_4230_; lean_object* v_options_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; uint8_t v_tag_4234_; 
v___x_4223_ = lean_st_ref_get(v___y_4221_);
v_env_4224_ = lean_ctor_get(v___x_4223_, 0);
lean_inc_ref(v_env_4224_);
lean_dec(v___x_4223_);
v___x_4225_ = 0;
v_env_4226_ = l_Lean_Environment_setRecordingDeps(v_env_4224_, v___x_4225_);
v___x_4227_ = lean_st_ref_get(v___y_4219_);
v_toCold_4228_ = lean_ctor_get(v___y_4220_, 0);
v_mctx_4229_ = lean_ctor_get(v___x_4227_, 0);
lean_inc_ref(v_mctx_4229_);
lean_dec(v___x_4227_);
v_lctx_4230_ = lean_ctor_get(v___y_4218_, 2);
v_options_4231_ = lean_ctor_get(v_toCold_4228_, 2);
lean_inc_ref(v_options_4231_);
lean_inc_ref(v_lctx_4230_);
v___x_4232_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4232_, 0, v_env_4226_);
lean_ctor_set(v___x_4232_, 1, v_mctx_4229_);
lean_ctor_set(v___x_4232_, 2, v_lctx_4230_);
lean_ctor_set(v___x_4232_, 3, v_options_4231_);
v___x_4233_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4233_, 0, v___x_4232_);
lean_ctor_set(v___x_4233_, 1, v_msgData_4217_);
v_tag_4234_ = 0;
struct lean_results_1 _res = {v___x_4233_, v_tag_4234_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_){
_start:
{
lean_object* v_res_4241_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(v_msgData_4235_, v___y_4236_, v___y_4237_, v___y_4238_, v___y_4239_);
v_res_4241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4241_, 0, _res.v0);
}
lean_dec(v___y_4239_);
lean_dec_ref(v___y_4238_);
lean_dec(v___y_4237_);
lean_dec_ref(v___y_4236_);
return v_res_4241_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(size_t v_sz_4242_, size_t v_i_4243_, lean_object* v_bs_4244_){
_start:
{
uint8_t v___x_4245_; 
v___x_4245_ = lean_usize_dec_lt(v_i_4243_, v_sz_4242_);
if (v___x_4245_ == 0)
{
return v_bs_4244_;
}
else
{
lean_object* v_v_4246_; lean_object* v_msg_4247_; lean_object* v___x_4248_; lean_object* v_bs_x27_4249_; size_t v___x_4250_; size_t v___x_4251_; lean_object* v___x_4252_; 
v_v_4246_ = lean_array_uget_borrowed(v_bs_4244_, v_i_4243_);
v_msg_4247_ = lean_ctor_get(v_v_4246_, 1);
lean_inc_ref(v_msg_4247_);
v___x_4248_ = lean_unsigned_to_nat(0u);
v_bs_x27_4249_ = lean_array_uset(v_bs_4244_, v_i_4243_, v___x_4248_);
v___x_4250_ = ((size_t)1ULL);
v___x_4251_ = lean_usize_add(v_i_4243_, v___x_4250_);
v___x_4252_ = lean_array_uset(v_bs_x27_4249_, v_i_4243_, v_msg_4247_);
v_i_4243_ = v___x_4251_;
v_bs_4244_ = v___x_4252_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_4254_, lean_object* v_i_4255_, lean_object* v_bs_4256_){
_start:
{
size_t v_sz_boxed_4257_; size_t v_i_boxed_4258_; lean_object* v_res_4259_; 
v_sz_boxed_4257_ = lean_unbox_usize(v_sz_4254_);
lean_dec(v_sz_4254_);
v_i_boxed_4258_ = lean_unbox_usize(v_i_4255_);
lean_dec(v_i_4255_);
v_res_4259_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(v_sz_boxed_4257_, v_i_boxed_4258_, v_bs_4256_);
return v_res_4259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(lean_object* v_oldTraces_4260_, lean_object* v_data_4261_, lean_object* v_ref_4262_, lean_object* v_msg_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_){
_start:
{
lean_object* v_toCold_4269_; lean_object* v_currRecDepth_4270_; lean_object* v_ref_4271_; uint16_t v_optionFlags_4272_; uint8_t v_suppressElabErrors_4273_; uint8_t v_checkDeprecated_4274_; uint8_t v_isRecordingDeps_4275_; lean_object* v_ref_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v_traceState_4279_; lean_object* v_traces_4280_; lean_object* v___x_4281_; size_t v_sz_4282_; size_t v___x_4283_; lean_object* v___x_4284_; lean_object* v_msg_4285_; lean_object* v___y_4286_; uint8_t v___y_4287_; lean_object* v___x_4288_; lean_object* v_traceState_4289_; lean_object* v_env_4290_; lean_object* v_nextMacroScope_4291_; lean_object* v_ngen_4292_; lean_object* v_auxDeclNGen_4293_; lean_object* v_cache_4294_; lean_object* v_recordedDeps_4295_; lean_object* v_messages_4296_; lean_object* v_infoState_4297_; lean_object* v_snapshotTasks_4298_; lean_object* v___x_4300_; uint8_t v_isShared_4301_; uint8_t v_isSharedCheck_4319_; 
v_toCold_4269_ = lean_ctor_get(v___y_4266_, 0);
v_currRecDepth_4270_ = lean_ctor_get(v___y_4266_, 1);
v_ref_4271_ = lean_ctor_get(v___y_4266_, 2);
v_optionFlags_4272_ = lean_ctor_get_uint16(v___y_4266_, sizeof(void*)*3);
v_suppressElabErrors_4273_ = lean_ctor_get_uint8(v___y_4266_, sizeof(void*)*3 + 2);
v_checkDeprecated_4274_ = lean_ctor_get_uint8(v___y_4266_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4275_ = lean_ctor_get_uint8(v___y_4266_, sizeof(void*)*3 + 4);
v_ref_4276_ = l_Lean_replaceRef(v_ref_4262_, v_ref_4271_);
lean_inc(v_currRecDepth_4270_);
lean_inc_ref(v_toCold_4269_);
v___x_4277_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4277_, 0, v_toCold_4269_);
lean_ctor_set(v___x_4277_, 1, v_currRecDepth_4270_);
lean_ctor_set(v___x_4277_, 2, v_ref_4276_);
lean_ctor_set_uint16(v___x_4277_, sizeof(void*)*3, v_optionFlags_4272_);
lean_ctor_set_uint8(v___x_4277_, sizeof(void*)*3 + 2, v_suppressElabErrors_4273_);
lean_ctor_set_uint8(v___x_4277_, sizeof(void*)*3 + 3, v_checkDeprecated_4274_);
lean_ctor_set_uint8(v___x_4277_, sizeof(void*)*3 + 4, v_isRecordingDeps_4275_);
v___x_4278_ = lean_st_ref_get(v___y_4267_);
v_traceState_4279_ = lean_ctor_get(v___x_4278_, 4);
lean_inc_ref(v_traceState_4279_);
lean_dec(v___x_4278_);
v_traces_4280_ = lean_ctor_get(v_traceState_4279_, 0);
lean_inc_ref(v_traces_4280_);
lean_dec_ref(v_traceState_4279_);
v___x_4281_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4280_);
lean_dec_ref(v_traces_4280_);
v_sz_4282_ = lean_array_size(v___x_4281_);
v___x_4283_ = ((size_t)0ULL);
v___x_4284_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(v_sz_4282_, v___x_4283_, v___x_4281_);
v_msg_4285_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4285_, 0, v_data_4261_);
lean_ctor_set(v_msg_4285_, 1, v_msg_4263_);
lean_ctor_set(v_msg_4285_, 2, v___x_4284_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(v_msg_4285_, v___y_4264_, v___y_4265_, v___x_4277_, v___y_4267_);
v___y_4286_ = _res.v0;
v___y_4287_ = _res.v1;
}
lean_dec_ref_known(v___x_4277_, 3);
v___x_4288_ = lean_st_ref_take(v___y_4267_);
v_traceState_4289_ = lean_ctor_get(v___x_4288_, 4);
v_env_4290_ = lean_ctor_get(v___x_4288_, 0);
v_nextMacroScope_4291_ = lean_ctor_get(v___x_4288_, 1);
v_ngen_4292_ = lean_ctor_get(v___x_4288_, 2);
v_auxDeclNGen_4293_ = lean_ctor_get(v___x_4288_, 3);
v_cache_4294_ = lean_ctor_get(v___x_4288_, 5);
v_recordedDeps_4295_ = lean_ctor_get(v___x_4288_, 6);
v_messages_4296_ = lean_ctor_get(v___x_4288_, 7);
v_infoState_4297_ = lean_ctor_get(v___x_4288_, 8);
v_snapshotTasks_4298_ = lean_ctor_get(v___x_4288_, 9);
v_isSharedCheck_4319_ = !lean_is_exclusive(v___x_4288_);
if (v_isSharedCheck_4319_ == 0)
{
v___x_4300_ = v___x_4288_;
v_isShared_4301_ = v_isSharedCheck_4319_;
goto v_resetjp_4299_;
}
else
{
lean_inc(v_snapshotTasks_4298_);
lean_inc(v_infoState_4297_);
lean_inc(v_messages_4296_);
lean_inc(v_recordedDeps_4295_);
lean_inc(v_cache_4294_);
lean_inc(v_traceState_4289_);
lean_inc(v_auxDeclNGen_4293_);
lean_inc(v_ngen_4292_);
lean_inc(v_nextMacroScope_4291_);
lean_inc(v_env_4290_);
lean_dec(v___x_4288_);
v___x_4300_ = lean_box(0);
v_isShared_4301_ = v_isSharedCheck_4319_;
goto v_resetjp_4299_;
}
v_resetjp_4299_:
{
uint64_t v_tid_4302_; lean_object* v___x_4304_; uint8_t v_isShared_4305_; uint8_t v_isSharedCheck_4317_; 
v_tid_4302_ = lean_ctor_get_uint64(v_traceState_4289_, sizeof(void*)*1);
v_isSharedCheck_4317_ = !lean_is_exclusive(v_traceState_4289_);
if (v_isSharedCheck_4317_ == 0)
{
lean_object* v_unused_4318_; 
v_unused_4318_ = lean_ctor_get(v_traceState_4289_, 0);
lean_dec(v_unused_4318_);
v___x_4304_ = v_traceState_4289_;
v_isShared_4305_ = v_isSharedCheck_4317_;
goto v_resetjp_4303_;
}
else
{
lean_dec(v_traceState_4289_);
v___x_4304_ = lean_box(0);
v_isShared_4305_ = v_isSharedCheck_4317_;
goto v_resetjp_4303_;
}
v_resetjp_4303_:
{
lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4310_; 
v___x_4306_ = lean_box(0);
v___x_4307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4307_, 0, v_ref_4262_);
lean_ctor_set(v___x_4307_, 1, v___y_4286_);
v___x_4308_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4260_, v___x_4307_);
if (v_isShared_4305_ == 0)
{
lean_ctor_set(v___x_4304_, 0, v___x_4308_);
v___x_4310_ = v___x_4304_;
goto v_reusejp_4309_;
}
else
{
lean_object* v_reuseFailAlloc_4316_; 
v_reuseFailAlloc_4316_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4316_, 0, v___x_4308_);
lean_ctor_set_uint64(v_reuseFailAlloc_4316_, sizeof(void*)*1, v_tid_4302_);
v___x_4310_ = v_reuseFailAlloc_4316_;
goto v_reusejp_4309_;
}
v_reusejp_4309_:
{
lean_object* v___x_4312_; 
if (v_isShared_4301_ == 0)
{
lean_ctor_set(v___x_4300_, 4, v___x_4310_);
v___x_4312_ = v___x_4300_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4315_; 
v_reuseFailAlloc_4315_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4315_, 0, v_env_4290_);
lean_ctor_set(v_reuseFailAlloc_4315_, 1, v_nextMacroScope_4291_);
lean_ctor_set(v_reuseFailAlloc_4315_, 2, v_ngen_4292_);
lean_ctor_set(v_reuseFailAlloc_4315_, 3, v_auxDeclNGen_4293_);
lean_ctor_set(v_reuseFailAlloc_4315_, 4, v___x_4310_);
lean_ctor_set(v_reuseFailAlloc_4315_, 5, v_cache_4294_);
lean_ctor_set(v_reuseFailAlloc_4315_, 6, v_recordedDeps_4295_);
lean_ctor_set(v_reuseFailAlloc_4315_, 7, v_messages_4296_);
lean_ctor_set(v_reuseFailAlloc_4315_, 8, v_infoState_4297_);
lean_ctor_set(v_reuseFailAlloc_4315_, 9, v_snapshotTasks_4298_);
v___x_4312_ = v_reuseFailAlloc_4315_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
lean_object* v___x_4313_; uint8_t v_tag_4314_; 
v___x_4313_ = lean_st_ref_put(v___y_4267_, v___x_4312_);
v_tag_4314_ = 0;
struct lean_results_1 _res = {v___x_4306_, v_tag_4314_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2___boxed(lean_object* v_oldTraces_4320_, lean_object* v_data_4321_, lean_object* v_ref_4322_, lean_object* v_msg_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_){
_start:
{
lean_object* v_res_4329_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(v_oldTraces_4320_, v_data_4321_, v_ref_4322_, v_msg_4323_, v___y_4324_, v___y_4325_, v___y_4326_, v___y_4327_);
v_res_4329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4329_, 0, _res.v0);
}
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
lean_dec(v___y_4325_);
lean_dec_ref(v___y_4324_);
return v_res_4329_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1(void){
_start:
{
lean_object* v___x_4331_; lean_object* v___x_4332_; 
v___x_4331_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0));
v___x_4332_ = l_Lean_stringToMessageData(v___x_4331_);
return v___x_4332_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(lean_object* v_cls_4333_, uint8_t v_collapsed_4334_, lean_object* v_tag_4335_, lean_object* v_opts_4336_, uint8_t v_clsEnabled_4337_, lean_object* v_oldTraces_4338_, lean_object* v_msg_4339_, lean_object* v_resStartStop_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
lean_object* v_fst_4346_; lean_object* v_snd_4347_; lean_object* v___y_4349_; lean_object* v___y_4350_; lean_object* v_data_4351_; lean_object* v_fst_4357_; lean_object* v_snd_4358_; lean_object* v___x_4359_; uint8_t v___x_4360_; lean_object* v___y_4362_; lean_object* v_a_4363_; uint8_t v___y_4378_; double v___y_4411_; 
v_fst_4346_ = lean_ctor_get(v_resStartStop_4340_, 0);
lean_inc(v_fst_4346_);
v_snd_4347_ = lean_ctor_get(v_resStartStop_4340_, 1);
lean_inc(v_snd_4347_);
lean_dec_ref(v_resStartStop_4340_);
v_fst_4357_ = lean_ctor_get(v_snd_4347_, 0);
lean_inc(v_fst_4357_);
v_snd_4358_ = lean_ctor_get(v_snd_4347_, 1);
lean_inc(v_snd_4358_);
lean_dec(v_snd_4347_);
v___x_4359_ = l_Lean_trace_profiler;
v___x_4360_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_opts_4336_, v___x_4359_);
if (v___x_4360_ == 0)
{
v___y_4378_ = v___x_4360_;
goto v___jp_4377_;
}
else
{
lean_object* v___x_4416_; uint8_t v___x_4417_; 
v___x_4416_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4417_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_opts_4336_, v___x_4416_);
if (v___x_4417_ == 0)
{
lean_object* v___x_4418_; lean_object* v___x_4419_; double v___x_4420_; double v___x_4421_; double v___x_4422_; 
v___x_4418_ = l_Lean_trace_profiler_threshold;
v___x_4419_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(v_opts_4336_, v___x_4418_);
v___x_4420_ = lean_float_of_nat(v___x_4419_);
lean_dec(v___x_4419_);
v___x_4421_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4422_ = lean_float_div(v___x_4420_, v___x_4421_);
v___y_4411_ = v___x_4422_;
goto v___jp_4410_;
}
else
{
lean_object* v___x_4423_; lean_object* v___x_4424_; double v___x_4425_; 
v___x_4423_ = l_Lean_trace_profiler_threshold;
v___x_4424_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(v_opts_4336_, v___x_4423_);
v___x_4425_ = lean_float_of_nat(v___x_4424_);
lean_dec(v___x_4424_);
v___y_4411_ = v___x_4425_;
goto v___jp_4410_;
}
}
v___jp_4348_:
{
lean_object* v___y_4352_; uint8_t v___y_4353_; 
lean_inc(v___y_4349_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(v_oldTraces_4338_, v_data_4351_, v___y_4349_, v___y_4350_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
v___y_4352_ = _res.v0;
v___y_4353_ = _res.v1;
}
if (v___y_4353_ == 0)
{
lean_object* v___y_4354_; uint8_t v___y_4355_; 
lean_dec(v___y_4352_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_fst_4346_);
v___y_4354_ = _res.v0;
v___y_4355_ = _res.v1;
}
lean_dec(v_fst_4346_);
struct lean_results_1 _res = {v___y_4354_, v___y_4355_};
return _res;
}
else
{
uint8_t v_tag_4356_; 
lean_dec(v_fst_4346_);
v_tag_4356_ = 1;
struct lean_results_1 _res = {v___y_4352_, v_tag_4356_};
return _res;
}
}
v___jp_4361_:
{
uint8_t v_result_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; double v___x_4367_; lean_object* v_data_4368_; 
v_result_4364_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(v_fst_4346_);
v___x_4365_ = lean_box(v_result_4364_);
v___x_4366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4366_, 0, v___x_4365_);
v___x_4367_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4335_);
lean_inc_ref(v___x_4366_);
lean_inc(v_cls_4333_);
v_data_4368_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4368_, 0, v_cls_4333_);
lean_ctor_set(v_data_4368_, 1, v___x_4366_);
lean_ctor_set(v_data_4368_, 2, v_tag_4335_);
lean_ctor_set_float(v_data_4368_, sizeof(void*)*3, v___x_4367_);
lean_ctor_set_float(v_data_4368_, sizeof(void*)*3 + 8, v___x_4367_);
lean_ctor_set_uint8(v_data_4368_, sizeof(void*)*3 + 16, v_collapsed_4334_);
if (v___x_4360_ == 0)
{
lean_dec_ref_known(v___x_4366_, 1);
lean_dec(v_snd_4358_);
lean_dec(v_fst_4357_);
lean_dec_ref(v_tag_4335_);
lean_dec(v_cls_4333_);
v___y_4349_ = v___y_4362_;
v___y_4350_ = v_a_4363_;
v_data_4351_ = v_data_4368_;
goto v___jp_4348_;
}
else
{
lean_object* v_data_4369_; double v___x_4370_; double v___x_4371_; 
lean_dec_ref_known(v_data_4368_, 3);
v_data_4369_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4369_, 0, v_cls_4333_);
lean_ctor_set(v_data_4369_, 1, v___x_4366_);
lean_ctor_set(v_data_4369_, 2, v_tag_4335_);
v___x_4370_ = lean_unbox_float(v_fst_4357_);
lean_dec(v_fst_4357_);
lean_ctor_set_float(v_data_4369_, sizeof(void*)*3, v___x_4370_);
v___x_4371_ = lean_unbox_float(v_snd_4358_);
lean_dec(v_snd_4358_);
lean_ctor_set_float(v_data_4369_, sizeof(void*)*3 + 8, v___x_4371_);
lean_ctor_set_uint8(v_data_4369_, sizeof(void*)*3 + 16, v_collapsed_4334_);
v___y_4349_ = v___y_4362_;
v___y_4350_ = v_a_4363_;
v_data_4351_ = v_data_4369_;
goto v___jp_4348_;
}
}
v___jp_4372_:
{
lean_object* v_ref_4373_; lean_object* v___x_4374_; 
v_ref_4373_ = lean_ctor_get(v___y_4343_, 2);
lean_inc(v___y_4344_);
lean_inc_ref(v___y_4343_);
lean_inc(v___y_4342_);
lean_inc_ref(v___y_4341_);
lean_inc(v_fst_4346_);
v___x_4374_ = lean_apply_6(v_msg_4339_, v_fst_4346_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_, lean_box(0));
if (lean_ptr_tag(v___x_4374_) == 0)
{
lean_object* v_a_4375_; 
v_a_4375_ = lean_ctor_get(v___x_4374_, 0);
lean_inc(v_a_4375_);
lean_dec_ref_known(v___x_4374_, 1);
v___y_4362_ = v_ref_4373_;
v_a_4363_ = v_a_4375_;
goto v___jp_4361_;
}
else
{
lean_object* v___x_4376_; 
lean_dec_ref_known(v___x_4374_, 1);
v___x_4376_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1);
v___y_4362_ = v_ref_4373_;
v_a_4363_ = v___x_4376_;
goto v___jp_4361_;
}
}
v___jp_4377_:
{
if (v_clsEnabled_4337_ == 0)
{
if (v___y_4378_ == 0)
{
lean_object* v___x_4379_; lean_object* v_traceState_4380_; lean_object* v_env_4381_; lean_object* v_nextMacroScope_4382_; lean_object* v_ngen_4383_; lean_object* v_auxDeclNGen_4384_; lean_object* v_cache_4385_; lean_object* v_recordedDeps_4386_; lean_object* v_messages_4387_; lean_object* v_infoState_4388_; lean_object* v_snapshotTasks_4389_; lean_object* v___x_4391_; uint8_t v_isShared_4392_; uint8_t v_isSharedCheck_4409_; 
lean_dec(v_snd_4358_);
lean_dec(v_fst_4357_);
lean_dec_ref(v_msg_4339_);
lean_dec_ref(v_tag_4335_);
lean_dec(v_cls_4333_);
v___x_4379_ = lean_st_ref_take(v___y_4344_);
v_traceState_4380_ = lean_ctor_get(v___x_4379_, 4);
v_env_4381_ = lean_ctor_get(v___x_4379_, 0);
v_nextMacroScope_4382_ = lean_ctor_get(v___x_4379_, 1);
v_ngen_4383_ = lean_ctor_get(v___x_4379_, 2);
v_auxDeclNGen_4384_ = lean_ctor_get(v___x_4379_, 3);
v_cache_4385_ = lean_ctor_get(v___x_4379_, 5);
v_recordedDeps_4386_ = lean_ctor_get(v___x_4379_, 6);
v_messages_4387_ = lean_ctor_get(v___x_4379_, 7);
v_infoState_4388_ = lean_ctor_get(v___x_4379_, 8);
v_snapshotTasks_4389_ = lean_ctor_get(v___x_4379_, 9);
v_isSharedCheck_4409_ = !lean_is_exclusive(v___x_4379_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4391_ = v___x_4379_;
v_isShared_4392_ = v_isSharedCheck_4409_;
goto v_resetjp_4390_;
}
else
{
lean_inc(v_snapshotTasks_4389_);
lean_inc(v_infoState_4388_);
lean_inc(v_messages_4387_);
lean_inc(v_recordedDeps_4386_);
lean_inc(v_cache_4385_);
lean_inc(v_traceState_4380_);
lean_inc(v_auxDeclNGen_4384_);
lean_inc(v_ngen_4383_);
lean_inc(v_nextMacroScope_4382_);
lean_inc(v_env_4381_);
lean_dec(v___x_4379_);
v___x_4391_ = lean_box(0);
v_isShared_4392_ = v_isSharedCheck_4409_;
goto v_resetjp_4390_;
}
v_resetjp_4390_:
{
uint64_t v_tid_4393_; lean_object* v_traces_4394_; lean_object* v___x_4396_; uint8_t v_isShared_4397_; uint8_t v_isSharedCheck_4408_; 
v_tid_4393_ = lean_ctor_get_uint64(v_traceState_4380_, sizeof(void*)*1);
v_traces_4394_ = lean_ctor_get(v_traceState_4380_, 0);
v_isSharedCheck_4408_ = !lean_is_exclusive(v_traceState_4380_);
if (v_isSharedCheck_4408_ == 0)
{
v___x_4396_ = v_traceState_4380_;
v_isShared_4397_ = v_isSharedCheck_4408_;
goto v_resetjp_4395_;
}
else
{
lean_inc(v_traces_4394_);
lean_dec(v_traceState_4380_);
v___x_4396_ = lean_box(0);
v_isShared_4397_ = v_isSharedCheck_4408_;
goto v_resetjp_4395_;
}
v_resetjp_4395_:
{
lean_object* v___x_4398_; lean_object* v___x_4400_; 
v___x_4398_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4338_, v_traces_4394_);
lean_dec_ref(v_traces_4394_);
if (v_isShared_4397_ == 0)
{
lean_ctor_set(v___x_4396_, 0, v___x_4398_);
v___x_4400_ = v___x_4396_;
goto v_reusejp_4399_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v___x_4398_);
lean_ctor_set_uint64(v_reuseFailAlloc_4407_, sizeof(void*)*1, v_tid_4393_);
v___x_4400_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4399_;
}
v_reusejp_4399_:
{
lean_object* v___x_4402_; 
if (v_isShared_4392_ == 0)
{
lean_ctor_set(v___x_4391_, 4, v___x_4400_);
v___x_4402_ = v___x_4391_;
goto v_reusejp_4401_;
}
else
{
lean_object* v_reuseFailAlloc_4406_; 
v_reuseFailAlloc_4406_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4406_, 0, v_env_4381_);
lean_ctor_set(v_reuseFailAlloc_4406_, 1, v_nextMacroScope_4382_);
lean_ctor_set(v_reuseFailAlloc_4406_, 2, v_ngen_4383_);
lean_ctor_set(v_reuseFailAlloc_4406_, 3, v_auxDeclNGen_4384_);
lean_ctor_set(v_reuseFailAlloc_4406_, 4, v___x_4400_);
lean_ctor_set(v_reuseFailAlloc_4406_, 5, v_cache_4385_);
lean_ctor_set(v_reuseFailAlloc_4406_, 6, v_recordedDeps_4386_);
lean_ctor_set(v_reuseFailAlloc_4406_, 7, v_messages_4387_);
lean_ctor_set(v_reuseFailAlloc_4406_, 8, v_infoState_4388_);
lean_ctor_set(v_reuseFailAlloc_4406_, 9, v_snapshotTasks_4389_);
v___x_4402_ = v_reuseFailAlloc_4406_;
goto v_reusejp_4401_;
}
v_reusejp_4401_:
{
lean_object* v___x_4403_; lean_object* v___y_4404_; uint8_t v___y_4405_; 
v___x_4403_ = lean_st_ref_put(v___y_4344_, v___x_4402_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_fst_4346_);
v___y_4404_ = _res.v0;
v___y_4405_ = _res.v1;
}
lean_dec(v_fst_4346_);
struct lean_results_1 _res = {v___y_4404_, v___y_4405_};
return _res;
}
}
}
}
}
else
{
goto v___jp_4372_;
}
}
else
{
goto v___jp_4372_;
}
}
v___jp_4410_:
{
double v___x_4412_; double v___x_4413_; double v___x_4414_; uint8_t v___x_4415_; 
v___x_4412_ = lean_unbox_float(v_snd_4358_);
v___x_4413_ = lean_unbox_float(v_fst_4357_);
v___x_4414_ = lean_float_sub(v___x_4412_, v___x_4413_);
v___x_4415_ = lean_float_decLt(v___y_4411_, v___x_4414_);
v___y_4378_ = v___x_4415_;
goto v___jp_4377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___boxed(lean_object* v_cls_4426_, lean_object* v_collapsed_4427_, lean_object* v_tag_4428_, lean_object* v_opts_4429_, lean_object* v_clsEnabled_4430_, lean_object* v_oldTraces_4431_, lean_object* v_msg_4432_, lean_object* v_resStartStop_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_){
_start:
{
uint8_t v_collapsed_boxed_4439_; uint8_t v_clsEnabled_boxed_4440_; lean_object* v_res_4441_; 
v_collapsed_boxed_4439_ = lean_unbox(v_collapsed_4427_);
v_clsEnabled_boxed_4440_ = lean_unbox(v_clsEnabled_4430_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(v_cls_4426_, v_collapsed_boxed_4439_, v_tag_4428_, v_opts_4429_, v_clsEnabled_boxed_4440_, v_oldTraces_4431_, v_msg_4432_, v_resStartStop_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___y_4437_);
v_res_4441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4441_, 0, _res.v0);
}
lean_dec(v___y_4437_);
lean_dec_ref(v___y_4436_);
lean_dec(v___y_4435_);
lean_dec_ref(v___y_4434_);
lean_dec_ref(v_opts_4429_);
return v_res_4441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxTheorem___lam__1(lean_object* v___x_4442_, lean_object* v___x_4443_, uint8_t v___x_4444_, lean_object* v___x_4445_, lean_object* v___f_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_){
_start:
{
lean_object* v_toCold_4452_; lean_object* v_options_4453_; uint8_t v_hasTrace_4454_; 
v_toCold_4452_ = lean_ctor_get(v___y_4449_, 0);
v_options_4453_ = lean_ctor_get(v_toCold_4452_, 2);
v_hasTrace_4454_ = lean_ctor_get_uint8(v_options_4453_, sizeof(void*)*1);
if (v_hasTrace_4454_ == 0)
{
uint8_t v_tag_4455_; 
lean_dec_ref(v___f_4446_);
lean_dec_ref(v___x_4445_);
lean_dec(v___x_4443_);
v_tag_4455_ = 0;
struct lean_results_1 _res = {v___x_4442_, v_tag_4455_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; uint8_t v___x_4459_; 
v_inheritedTraceOptions_4456_ = lean_ctor_get(v_toCold_4452_, 11);
v___x_4457_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12));
lean_inc(v___x_4443_);
v___x_4458_ = l_Lean_Name_append(v___x_4457_, v___x_4443_);
v___x_4459_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4456_, v_options_4453_, v___x_4458_);
lean_dec(v___x_4458_);
if (v___x_4459_ == 0)
{
lean_object* v___x_4490_; uint8_t v___x_4491_; 
v___x_4490_ = l_Lean_trace_profiler;
v___x_4491_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_options_4453_, v___x_4490_);
if (v___x_4491_ == 0)
{
uint8_t v_tag_4492_; 
lean_dec_ref(v___f_4446_);
lean_dec_ref(v___x_4445_);
lean_dec(v___x_4443_);
v_tag_4492_ = 0;
struct lean_results_1 _res = {v___x_4442_, v_tag_4492_};
return _res;
}
else
{
goto v___jp_4460_;
}
}
else
{
goto v___jp_4460_;
}
v___jp_4460_:
{
lean_object* v___y_4461_; uint8_t v___y_4462_; lean_object* v___x_4463_; uint8_t v___x_4464_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(v___y_4450_);
v___y_4461_ = _res.v0;
v___y_4462_ = _res.v1;
}
v___x_4463_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4464_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_options_4453_, v___x_4463_);
if (v___x_4464_ == 0)
{
lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; double v___x_4468_; double v___x_4469_; double v___x_4470_; double v___x_4471_; double v___x_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; 
v___x_4465_ = lean_io_mono_nanos_now();
v___x_4466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4466_, 0, v___x_4442_);
v___x_4467_ = lean_io_mono_nanos_now();
v___x_4468_ = lean_float_of_nat(v___x_4465_);
lean_dec(v___x_4465_);
v___x_4469_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4470_ = lean_float_div(v___x_4468_, v___x_4469_);
v___x_4471_ = lean_float_of_nat(v___x_4467_);
lean_dec(v___x_4467_);
v___x_4472_ = lean_float_div(v___x_4471_, v___x_4469_);
v___x_4473_ = lean_box_float(v___x_4470_);
v___x_4474_ = lean_box_float(v___x_4472_);
v___x_4475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4475_, 0, v___x_4473_);
lean_ctor_set(v___x_4475_, 1, v___x_4474_);
v___x_4476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4476_, 0, v___x_4466_);
lean_ctor_set(v___x_4476_, 1, v___x_4475_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(v___x_4443_, v___x_4444_, v___x_4445_, v_options_4453_, v___x_4459_, v___y_4461_, v___f_4446_, v___x_4476_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_);
}
else
{
lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; double v___x_4482_; double v___x_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; 
v___x_4479_ = lean_io_get_num_heartbeats();
v___x_4480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4480_, 0, v___x_4442_);
v___x_4481_ = lean_io_get_num_heartbeats();
v___x_4482_ = lean_float_of_nat(v___x_4479_);
lean_dec(v___x_4479_);
v___x_4483_ = lean_float_of_nat(v___x_4481_);
lean_dec(v___x_4481_);
v___x_4484_ = lean_box_float(v___x_4482_);
v___x_4485_ = lean_box_float(v___x_4483_);
v___x_4486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4486_, 0, v___x_4484_);
lean_ctor_set(v___x_4486_, 1, v___x_4485_);
v___x_4487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4487_, 0, v___x_4480_);
lean_ctor_set(v___x_4487_, 1, v___x_4486_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(v___x_4443_, v___x_4444_, v___x_4445_, v_options_4453_, v___x_4459_, v___y_4461_, v___f_4446_, v___x_4487_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__1___boxed(lean_object* v___x_4493_, lean_object* v___x_4494_, lean_object* v___x_4495_, lean_object* v___x_4496_, lean_object* v___f_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_){
_start:
{
uint8_t v___x_7099__boxed_4503_; lean_object* v_res_4504_; 
v___x_7099__boxed_4503_ = lean_unbox(v___x_4495_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem___lam__1(v___x_4493_, v___x_4494_, v___x_7099__boxed_4503_, v___x_4496_, v___f_4497_, v___y_4498_, v___y_4499_, v___y_4500_, v___y_4501_);
v_res_4504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4504_, 0, _res.v0);
}
lean_dec(v___y_4501_);
lean_dec_ref(v___y_4500_);
lean_dec(v___y_4499_);
lean_dec_ref(v___y_4498_);
return v_res_4504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAuxTheorem(lean_object* v_type_4513_, lean_object* v_value_4514_, uint8_t v_zetaDelta_4515_, lean_object* v_kind_x3f_4516_, uint8_t v_cache_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_){
_start:
{
lean_object* v___x_4523_; lean_object* v___y_4524_; uint8_t v___y_4525_; 
v___x_4523_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Closure_mkValueTypeClosure(v_type_4513_, v_value_4514_, v_zetaDelta_4515_, v_a_4518_, v_a_4519_, v_a_4520_, v_a_4521_);
v___y_4524_ = _res.v0;
v___y_4525_ = _res.v1;
}
if (v___y_4525_ == 0)
{
lean_object* v_levelParams_4526_; lean_object* v_type_4527_; lean_object* v_value_4528_; lean_object* v_levelArgs_4529_; lean_object* v_exprArgs_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___f_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; uint8_t v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; lean_object* v___f_4548_; lean_object* v___x_4549_; lean_object* v___y_4550_; uint8_t v___y_4551_; 
v_levelParams_4526_ = lean_ctor_get(v___y_4524_, 0);
lean_inc_ref(v_levelParams_4526_);
v_type_4527_ = lean_ctor_get(v___y_4524_, 1);
lean_inc_ref(v_type_4527_);
v_value_4528_ = lean_ctor_get(v___y_4524_, 2);
lean_inc_ref(v_value_4528_);
v_levelArgs_4529_ = lean_ctor_get(v___y_4524_, 3);
lean_inc_ref(v_levelArgs_4529_);
v_exprArgs_4530_ = lean_ctor_get(v___y_4524_, 4);
lean_inc_ref(v_exprArgs_4530_);
lean_dec(v___y_4524_);
v___x_4531_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4520_);
v___x_4532_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__0));
v___f_4533_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__1));
v___x_4534_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__3));
v___x_4535_ = lean_unsigned_to_nat(2u);
v___x_4536_ = lean_mk_empty_array_with_capacity(v___x_4535_);
v___x_4537_ = lean_array_push(v___x_4536_, v_type_4527_);
v___x_4538_ = lean_array_push(v___x_4537_, v_value_4528_);
v___x_4539_ = lean_sharecommon_quick(v___x_4538_);
lean_dec_ref(v___x_4538_);
v___x_4540_ = lean_unsigned_to_nat(0u);
v___x_4541_ = lean_array_get(v___x_4523_, v___x_4539_, v___x_4540_);
v___x_4542_ = lean_unsigned_to_nat(1u);
v___x_4543_ = lean_array_get(v___x_4523_, v___x_4539_, v___x_4542_);
lean_dec(v___x_4539_);
v___x_4544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4544_, 0, v___x_4541_);
lean_ctor_set(v___x_4544_, 1, v___x_4543_);
v___x_4545_ = 1;
v___x_4546_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0));
v___x_4547_ = lean_box(v___x_4545_);
v___f_4548_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxTheorem___lam__1___boxed), 10, 5);
lean_closure_set(v___f_4548_, 0, v___x_4544_);
lean_closure_set(v___f_4548_, 1, v___x_4534_);
lean_closure_set(v___f_4548_, 2, v___x_4547_);
lean_closure_set(v___f_4548_, 3, v___x_4546_);
lean_closure_set(v___f_4548_, 4, v___f_4533_);
v___x_4549_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(v___x_4532_, v___x_4531_, v___f_4548_, v___x_4549_, v_a_4518_, v_a_4519_, v_a_4520_, v_a_4521_);
v___y_4550_ = _res.v0;
v___y_4551_ = _res.v1;
}
lean_dec_ref(v___x_4531_);
if (v___y_4551_ == 0)
{
lean_object* v_fst_4552_; lean_object* v_snd_4553_; lean_object* v___x_4554_; uint8_t v___x_4555_; lean_object* v___y_4556_; uint8_t v___y_4557_; 
v_fst_4552_ = lean_ctor_get(v___y_4550_, 0);
lean_inc(v_fst_4552_);
v_snd_4553_ = lean_ctor_get(v___y_4550_, 1);
lean_inc(v_snd_4553_);
lean_dec(v___y_4550_);
v___x_4554_ = lean_array_to_list(v_levelParams_4526_);
v___x_4555_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxLemma(v___x_4554_, v_fst_4552_, v_snd_4553_, v_kind_x3f_4516_, v_cache_4517_, v___x_4555_, v___x_4555_, v___x_4555_, v_a_4518_, v_a_4519_, v_a_4520_, v_a_4521_);
v___y_4556_ = _res.v0;
v___y_4557_ = _res.v1;
}
if (v___y_4557_ == 0)
{
lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; uint8_t v_tag_4561_; 
v___x_4558_ = lean_array_to_list(v_levelArgs_4529_);
v___x_4559_ = l_Lean_mkConst(v___y_4556_, v___x_4558_);
v___x_4560_ = l_Lean_mkAppN(v___x_4559_, v_exprArgs_4530_);
lean_dec_ref(v_exprArgs_4530_);
v_tag_4561_ = 0;
struct lean_results_1 _res = {v___x_4560_, v_tag_4561_};
return _res;
}
else
{
uint8_t v_tag_4562_; 
lean_dec_ref(v_exprArgs_4530_);
lean_dec_ref(v_levelArgs_4529_);
v_tag_4562_ = 1;
struct lean_results_1 _res = {v___y_4556_, v_tag_4562_};
return _res;
}
}
else
{
uint8_t v_tag_4563_; 
lean_dec_ref(v_exprArgs_4530_);
lean_dec_ref(v_levelArgs_4529_);
lean_dec_ref(v_levelParams_4526_);
lean_dec(v_kind_x3f_4516_);
v_tag_4563_ = 1;
struct lean_results_1 _res = {v___y_4550_, v_tag_4563_};
return _res;
}
}
else
{
uint8_t v_tag_4564_; 
lean_dec(v_kind_x3f_4516_);
v_tag_4564_ = 1;
struct lean_results_1 _res = {v___y_4524_, v_tag_4564_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___boxed(lean_object* v_type_4565_, lean_object* v_value_4566_, lean_object* v_zetaDelta_4567_, lean_object* v_kind_x3f_4568_, lean_object* v_cache_4569_, lean_object* v_a_4570_, lean_object* v_a_4571_, lean_object* v_a_4572_, lean_object* v_a_4573_, lean_object* v_a_4574_){
_start:
{
uint8_t v_zetaDelta_boxed_4575_; uint8_t v_cache_boxed_4576_; lean_object* v_res_4577_; 
v_zetaDelta_boxed_4575_ = lean_unbox(v_zetaDelta_4567_);
v_cache_boxed_4576_ = lean_unbox(v_cache_4569_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem(v_type_4565_, v_value_4566_, v_zetaDelta_boxed_4575_, v_kind_x3f_4568_, v_cache_boxed_4576_, v_a_4570_, v_a_4571_, v_a_4572_, v_a_4573_);
v_res_4577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4577_, 0, _res.v0);
}
lean_dec(v_a_4573_);
lean_dec_ref(v_a_4572_);
lean_dec(v_a_4571_);
lean_dec_ref(v_a_4570_);
return v_res_4577_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3(lean_object* v_00_u03b1_4578_, lean_object* v_x_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_x_4579_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4587_, lean_object* v_x_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_){
_start:
{
lean_object* v_res_4594_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3(v_00_u03b1_4587_, v_x_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_);
v_res_4594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4594_, 0, _res.v0);
}
lean_dec(v___y_4592_);
lean_dec_ref(v___y_4591_);
lean_dec(v___y_4590_);
lean_dec_ref(v___y_4589_);
lean_dec_ref(v_x_4588_);
return v_res_4594_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; 
v___x_4635_ = lean_unsigned_to_nat(3854626128u);
v___x_4636_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_));
v___x_4637_ = l_Lean_Name_num___override(v___x_4636_, v___x_4635_);
return v___x_4637_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v___x_4641_; 
v___x_4639_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_));
v___x_4640_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_4641_ = l_Lean_Name_str___override(v___x_4640_, v___x_4639_);
return v___x_4641_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4645_; 
v___x_4643_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_));
v___x_4644_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_4645_ = l_Lean_Name_str___override(v___x_4644_, v___x_4643_);
return v___x_4645_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; 
v___x_4646_ = lean_unsigned_to_nat(2u);
v___x_4647_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_4648_ = l_Lean_Name_num___override(v___x_4647_, v___x_4646_);
return v___x_4648_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4650_; uint8_t v___x_4651_; lean_object* v___x_4652_; lean_object* v___y_4653_; uint8_t v___y_4654_; 
v___x_4650_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
v___x_4651_ = 0;
v___x_4652_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_4650_, v___x_4651_, v___x_4652_);
v___y_4653_ = _res.v0;
v___y_4654_ = _res.v1;
}
if (v___y_4654_ == 0)
{
lean_object* v___x_4655_; 
lean_dec(v___y_4653_);
v___x_4655_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__3));
return l_Lean_registerTraceClass(v___x_4655_, v___x_4651_, v___x_4652_);
}
else
{
struct lean_results_1 _res = {v___y_4653_, v___y_4654_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2____boxed(lean_object* v_a_4658_){
_start:
{
lean_object* v_res_4659_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_();
v_res_4659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4659_, 0, _res.v0);
}
return v_res_4659_;
}
}
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_AuxLemma(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ForEachExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Closure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_AuxLemma(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Closure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_AuxLemma(uint8_t builtin);
lean_object* initialize_Lean_Util_ForEachExpr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Closure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_AuxLemma(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Closure(builtin);
}
#ifdef __cplusplus
}
#endif
