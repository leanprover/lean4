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
lean_object* l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getValue_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getZetaDeltaFVarIds___redArg(lean_object*);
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
lean_object* l_Lean_Meta_mkAuxLemma(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Closure_visitExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_visitExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_visitExpr___closed__0_value;
static const lean_closure_object l_Lean_Meta_Closure_visitExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Closure_visitExpr___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_visitExpr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "u"};
static const lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 178, 247, 241, 102, 42, 87, 174)}};
static const lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_preprocess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Closure_mkNextUserName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_process(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosure(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinition(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinitionFor(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinitionFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitLevel(lean_object* v_f_7_, lean_object* v_u_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v___x_61_; 
v___x_16_ = ((lean_object*)(l_Lean_Meta_Closure_visitLevel___closed__0));
v___x_17_ = ((lean_object*)(l_Lean_Meta_Closure_visitLevel___closed__1));
v___x_61_ = l_Lean_Level_hasMVar(v_u_8_);
if (v___x_61_ == 0)
{
uint8_t v___x_62_; 
v___x_62_ = l_Lean_Level_hasParam(v_u_8_);
if (v___x_62_ == 0)
{
lean_object* v___x_63_; 
lean_dec_ref(v_f_7_);
v___x_63_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_63_, 0, v_u_8_);
return v___x_63_;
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
lean_object* v_val_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_60_; 
lean_dec(v_u_8_);
lean_dec_ref(v_f_7_);
v_val_53_ = lean_ctor_get(v___x_21_, 0);
v_isSharedCheck_60_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_60_ == 0)
{
v___x_55_ = v___x_21_;
v_isShared_56_ = v_isSharedCheck_60_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_val_53_);
lean_dec(v___x_21_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_60_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_58_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set_tag(v___x_55_, 0);
v___x_58_ = v___x_55_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v_val_53_);
v___x_58_ = v_reuseFailAlloc_59_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
return v___x_58_;
}
}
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
lean_object* v_a_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_52_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
v_isSharedCheck_52_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_52_ == 0)
{
v___x_25_ = v___x_22_;
v_isShared_26_ = v_isSharedCheck_52_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_a_23_);
lean_dec(v___x_22_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_52_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v___x_27_; lean_object* v_visitedLevel_28_; lean_object* v_visitedExpr_29_; lean_object* v_levelParams_30_; lean_object* v_nextLevelIdx_31_; lean_object* v_levelArgs_32_; lean_object* v_newLocalDecls_33_; lean_object* v_newLocalDeclsForMVars_34_; lean_object* v_newLetDecls_35_; lean_object* v_nextExprIdx_36_; lean_object* v_exprMVarArgs_37_; lean_object* v_exprFVarArgs_38_; lean_object* v_toProcess_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_51_; 
v___x_27_ = lean_st_ref_take(v_a_10_);
v_visitedLevel_28_ = lean_ctor_get(v___x_27_, 0);
v_visitedExpr_29_ = lean_ctor_get(v___x_27_, 1);
v_levelParams_30_ = lean_ctor_get(v___x_27_, 2);
v_nextLevelIdx_31_ = lean_ctor_get(v___x_27_, 3);
v_levelArgs_32_ = lean_ctor_get(v___x_27_, 4);
v_newLocalDecls_33_ = lean_ctor_get(v___x_27_, 5);
v_newLocalDeclsForMVars_34_ = lean_ctor_get(v___x_27_, 6);
v_newLetDecls_35_ = lean_ctor_get(v___x_27_, 7);
v_nextExprIdx_36_ = lean_ctor_get(v___x_27_, 8);
v_exprMVarArgs_37_ = lean_ctor_get(v___x_27_, 9);
v_exprFVarArgs_38_ = lean_ctor_get(v___x_27_, 10);
v_toProcess_39_ = lean_ctor_get(v___x_27_, 11);
v_isSharedCheck_51_ = !lean_is_exclusive(v___x_27_);
if (v_isSharedCheck_51_ == 0)
{
v___x_41_ = v___x_27_;
v_isShared_42_ = v_isSharedCheck_51_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_toProcess_39_);
lean_inc(v_exprFVarArgs_38_);
lean_inc(v_exprMVarArgs_37_);
lean_inc(v_nextExprIdx_36_);
lean_inc(v_newLetDecls_35_);
lean_inc(v_newLocalDeclsForMVars_34_);
lean_inc(v_newLocalDecls_33_);
lean_inc(v_levelArgs_32_);
lean_inc(v_nextLevelIdx_31_);
lean_inc(v_levelParams_30_);
lean_inc(v_visitedExpr_29_);
lean_inc(v_visitedLevel_28_);
lean_dec(v___x_27_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_51_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_43_; lean_object* v___x_45_; 
lean_inc(v_a_23_);
v___x_43_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_16_, v___x_17_, v_visitedLevel_28_, v_u_8_, v_a_23_);
if (v_isShared_42_ == 0)
{
lean_ctor_set(v___x_41_, 0, v___x_43_);
v___x_45_ = v___x_41_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v___x_43_);
lean_ctor_set(v_reuseFailAlloc_50_, 1, v_visitedExpr_29_);
lean_ctor_set(v_reuseFailAlloc_50_, 2, v_levelParams_30_);
lean_ctor_set(v_reuseFailAlloc_50_, 3, v_nextLevelIdx_31_);
lean_ctor_set(v_reuseFailAlloc_50_, 4, v_levelArgs_32_);
lean_ctor_set(v_reuseFailAlloc_50_, 5, v_newLocalDecls_33_);
lean_ctor_set(v_reuseFailAlloc_50_, 6, v_newLocalDeclsForMVars_34_);
lean_ctor_set(v_reuseFailAlloc_50_, 7, v_newLetDecls_35_);
lean_ctor_set(v_reuseFailAlloc_50_, 8, v_nextExprIdx_36_);
lean_ctor_set(v_reuseFailAlloc_50_, 9, v_exprMVarArgs_37_);
lean_ctor_set(v_reuseFailAlloc_50_, 10, v_exprFVarArgs_38_);
lean_ctor_set(v_reuseFailAlloc_50_, 11, v_toProcess_39_);
v___x_45_ = v_reuseFailAlloc_50_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_46_ = lean_st_ref_put(v_a_10_, v___x_45_);
if (v_isShared_26_ == 0)
{
v___x_48_ = v___x_25_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_a_23_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
}
}
else
{
lean_dec(v_u_8_);
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitLevel___boxed(lean_object* v_f_64_, lean_object* v_u_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Lean_Meta_Closure_visitLevel(v_f_64_, v_u_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitExpr(lean_object* v_f_76_, lean_object* v_e_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_130_; 
v___x_85_ = ((lean_object*)(l_Lean_Meta_Closure_visitExpr___closed__0));
v___x_86_ = ((lean_object*)(l_Lean_Meta_Closure_visitExpr___closed__1));
v___x_130_ = l_Lean_Expr_hasLevelParam(v_e_77_);
if (v___x_130_ == 0)
{
uint8_t v___x_131_; 
v___x_131_ = l_Lean_Expr_hasFVar(v_e_77_);
if (v___x_131_ == 0)
{
uint8_t v___x_132_; 
v___x_132_ = l_Lean_Expr_hasMVar(v_e_77_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; 
lean_dec_ref(v_f_76_);
v___x_133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_133_, 0, v_e_77_);
return v___x_133_;
}
else
{
goto v___jp_87_;
}
}
else
{
goto v___jp_87_;
}
}
else
{
goto v___jp_87_;
}
v___jp_87_:
{
lean_object* v___x_88_; lean_object* v_visitedExpr_89_; lean_object* v___x_90_; 
v___x_88_ = lean_st_ref_get(v_a_79_);
v_visitedExpr_89_ = lean_ctor_get(v___x_88_, 1);
lean_inc_ref(v_visitedExpr_89_);
lean_dec(v___x_88_);
lean_inc_ref(v_e_77_);
v___x_90_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_85_, v___x_86_, v_visitedExpr_89_, v_e_77_);
lean_dec_ref(v_visitedExpr_89_);
if (!lean_is_scalar(v___x_90_))
{
lean_object* v_val_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_129_; 
lean_dec_ref(v_e_77_);
lean_dec_ref(v_f_76_);
v_val_122_ = lean_ctor_get(v___x_90_, 0);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_90_);
if (v_isSharedCheck_129_ == 0)
{
v___x_124_ = v___x_90_;
v_isShared_125_ = v_isSharedCheck_129_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_val_122_);
lean_dec(v___x_90_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_129_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_127_; 
if (v_isShared_125_ == 0)
{
lean_ctor_set_tag(v___x_124_, 0);
v___x_127_ = v___x_124_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_val_122_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
else
{
lean_object* v___x_91_; 
lean_inc(v_a_83_);
lean_inc_ref(v_a_82_);
lean_inc(v_a_81_);
lean_inc_ref(v_a_80_);
lean_inc(v_a_79_);
lean_inc_ref(v_a_78_);
lean_inc_ref(v_e_77_);
v___x_91_ = lean_apply_8(v_f_76_, v_e_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, lean_box(0));
if (lean_ptr_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_121_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
v_isSharedCheck_121_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_121_ == 0)
{
v___x_94_ = v___x_91_;
v_isShared_95_ = v_isSharedCheck_121_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_a_92_);
lean_dec(v___x_91_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_121_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_96_; lean_object* v_visitedLevel_97_; lean_object* v_visitedExpr_98_; lean_object* v_levelParams_99_; lean_object* v_nextLevelIdx_100_; lean_object* v_levelArgs_101_; lean_object* v_newLocalDecls_102_; lean_object* v_newLocalDeclsForMVars_103_; lean_object* v_newLetDecls_104_; lean_object* v_nextExprIdx_105_; lean_object* v_exprMVarArgs_106_; lean_object* v_exprFVarArgs_107_; lean_object* v_toProcess_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_120_; 
v___x_96_ = lean_st_ref_take(v_a_79_);
v_visitedLevel_97_ = lean_ctor_get(v___x_96_, 0);
v_visitedExpr_98_ = lean_ctor_get(v___x_96_, 1);
v_levelParams_99_ = lean_ctor_get(v___x_96_, 2);
v_nextLevelIdx_100_ = lean_ctor_get(v___x_96_, 3);
v_levelArgs_101_ = lean_ctor_get(v___x_96_, 4);
v_newLocalDecls_102_ = lean_ctor_get(v___x_96_, 5);
v_newLocalDeclsForMVars_103_ = lean_ctor_get(v___x_96_, 6);
v_newLetDecls_104_ = lean_ctor_get(v___x_96_, 7);
v_nextExprIdx_105_ = lean_ctor_get(v___x_96_, 8);
v_exprMVarArgs_106_ = lean_ctor_get(v___x_96_, 9);
v_exprFVarArgs_107_ = lean_ctor_get(v___x_96_, 10);
v_toProcess_108_ = lean_ctor_get(v___x_96_, 11);
v_isSharedCheck_120_ = !lean_is_exclusive(v___x_96_);
if (v_isSharedCheck_120_ == 0)
{
v___x_110_ = v___x_96_;
v_isShared_111_ = v_isSharedCheck_120_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_toProcess_108_);
lean_inc(v_exprFVarArgs_107_);
lean_inc(v_exprMVarArgs_106_);
lean_inc(v_nextExprIdx_105_);
lean_inc(v_newLetDecls_104_);
lean_inc(v_newLocalDeclsForMVars_103_);
lean_inc(v_newLocalDecls_102_);
lean_inc(v_levelArgs_101_);
lean_inc(v_nextLevelIdx_100_);
lean_inc(v_levelParams_99_);
lean_inc(v_visitedExpr_98_);
lean_inc(v_visitedLevel_97_);
lean_dec(v___x_96_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_120_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v___x_114_; 
lean_inc(v_a_92_);
v___x_112_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_85_, v___x_86_, v_visitedExpr_98_, v_e_77_, v_a_92_);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 1, v___x_112_);
v___x_114_ = v___x_110_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v_visitedLevel_97_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v_levelParams_99_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v_nextLevelIdx_100_);
lean_ctor_set(v_reuseFailAlloc_119_, 4, v_levelArgs_101_);
lean_ctor_set(v_reuseFailAlloc_119_, 5, v_newLocalDecls_102_);
lean_ctor_set(v_reuseFailAlloc_119_, 6, v_newLocalDeclsForMVars_103_);
lean_ctor_set(v_reuseFailAlloc_119_, 7, v_newLetDecls_104_);
lean_ctor_set(v_reuseFailAlloc_119_, 8, v_nextExprIdx_105_);
lean_ctor_set(v_reuseFailAlloc_119_, 9, v_exprMVarArgs_106_);
lean_ctor_set(v_reuseFailAlloc_119_, 10, v_exprFVarArgs_107_);
lean_ctor_set(v_reuseFailAlloc_119_, 11, v_toProcess_108_);
v___x_114_ = v_reuseFailAlloc_119_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_115_; lean_object* v___x_117_; 
v___x_115_ = lean_st_ref_put(v_a_79_, v___x_114_);
if (v_isShared_95_ == 0)
{
v___x_117_ = v___x_94_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_a_92_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_77_);
return v___x_91_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_visitExpr___boxed(lean_object* v_f_134_, lean_object* v_e_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lean_Meta_Closure_visitExpr(v_f_134_, v_e_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec_ref(v_a_136_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg(lean_object* v_u_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___x_150_; lean_object* v_nextLevelIdx_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v_visitedLevel_155_; lean_object* v_visitedExpr_156_; lean_object* v_levelParams_157_; lean_object* v_nextLevelIdx_158_; lean_object* v_levelArgs_159_; lean_object* v_newLocalDecls_160_; lean_object* v_newLocalDeclsForMVars_161_; lean_object* v_newLetDecls_162_; lean_object* v_nextExprIdx_163_; lean_object* v_exprMVarArgs_164_; lean_object* v_exprFVarArgs_165_; lean_object* v_toProcess_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_180_; 
v___x_150_ = lean_st_ref_get(v_a_148_);
v_nextLevelIdx_151_ = lean_ctor_get(v___x_150_, 3);
lean_inc(v_nextLevelIdx_151_);
lean_dec(v___x_150_);
v___x_152_ = ((lean_object*)(l_Lean_Meta_Closure_mkNewLevelParam___redArg___closed__1));
v___x_153_ = lean_name_append_index_after(v___x_152_, v_nextLevelIdx_151_);
v___x_154_ = lean_st_ref_take(v_a_148_);
v_visitedLevel_155_ = lean_ctor_get(v___x_154_, 0);
v_visitedExpr_156_ = lean_ctor_get(v___x_154_, 1);
v_levelParams_157_ = lean_ctor_get(v___x_154_, 2);
v_nextLevelIdx_158_ = lean_ctor_get(v___x_154_, 3);
v_levelArgs_159_ = lean_ctor_get(v___x_154_, 4);
v_newLocalDecls_160_ = lean_ctor_get(v___x_154_, 5);
v_newLocalDeclsForMVars_161_ = lean_ctor_get(v___x_154_, 6);
v_newLetDecls_162_ = lean_ctor_get(v___x_154_, 7);
v_nextExprIdx_163_ = lean_ctor_get(v___x_154_, 8);
v_exprMVarArgs_164_ = lean_ctor_get(v___x_154_, 9);
v_exprFVarArgs_165_ = lean_ctor_get(v___x_154_, 10);
v_toProcess_166_ = lean_ctor_get(v___x_154_, 11);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_154_);
if (v_isSharedCheck_180_ == 0)
{
v___x_168_ = v___x_154_;
v_isShared_169_ = v_isSharedCheck_180_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_toProcess_166_);
lean_inc(v_exprFVarArgs_165_);
lean_inc(v_exprMVarArgs_164_);
lean_inc(v_nextExprIdx_163_);
lean_inc(v_newLetDecls_162_);
lean_inc(v_newLocalDeclsForMVars_161_);
lean_inc(v_newLocalDecls_160_);
lean_inc(v_levelArgs_159_);
lean_inc(v_nextLevelIdx_158_);
lean_inc(v_levelParams_157_);
lean_inc(v_visitedExpr_156_);
lean_inc(v_visitedLevel_155_);
lean_dec(v___x_154_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_180_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_175_; 
lean_inc(v___x_153_);
v___x_170_ = lean_array_push(v_levelParams_157_, v___x_153_);
v___x_171_ = lean_unsigned_to_nat(1u);
v___x_172_ = lean_nat_add(v_nextLevelIdx_158_, v___x_171_);
lean_dec(v_nextLevelIdx_158_);
v___x_173_ = lean_array_push(v_levelArgs_159_, v_u_147_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 4, v___x_173_);
lean_ctor_set(v___x_168_, 3, v___x_172_);
lean_ctor_set(v___x_168_, 2, v___x_170_);
v___x_175_ = v___x_168_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_visitedLevel_155_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_visitedExpr_156_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v___x_170_);
lean_ctor_set(v_reuseFailAlloc_179_, 3, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_179_, 4, v___x_173_);
lean_ctor_set(v_reuseFailAlloc_179_, 5, v_newLocalDecls_160_);
lean_ctor_set(v_reuseFailAlloc_179_, 6, v_newLocalDeclsForMVars_161_);
lean_ctor_set(v_reuseFailAlloc_179_, 7, v_newLetDecls_162_);
lean_ctor_set(v_reuseFailAlloc_179_, 8, v_nextExprIdx_163_);
lean_ctor_set(v_reuseFailAlloc_179_, 9, v_exprMVarArgs_164_);
lean_ctor_set(v_reuseFailAlloc_179_, 10, v_exprFVarArgs_165_);
lean_ctor_set(v_reuseFailAlloc_179_, 11, v_toProcess_166_);
v___x_175_ = v_reuseFailAlloc_179_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_176_ = lean_st_ref_put(v_a_148_, v___x_175_);
v___x_177_ = l_Lean_mkLevelParam(v___x_153_);
v___x_178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
return v___x_178_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___redArg___boxed(lean_object* v_u_181_, lean_object* v_a_182_, lean_object* v_a_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_Meta_Closure_mkNewLevelParam___redArg(v_u_181_, v_a_182_);
lean_dec(v_a_182_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam(lean_object* v_u_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = l_Lean_Meta_Closure_mkNewLevelParam___redArg(v_u_185_, v_a_187_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNewLevelParam___boxed(lean_object* v_u_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Meta_Closure_mkNewLevelParam(v_u_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_collectLevelAux_spec__0(lean_object* v_msg_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = lean_box(0);
v___x_205_ = lean_panic_fn_borrowed(v___x_204_, v_msg_203_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(lean_object* v_a_206_, lean_object* v_x_207_){
_start:
{
if (!lean_is_scalar(v_x_207_))
{
lean_object* v_key_209_; lean_object* v_value_210_; lean_object* v_tail_211_; uint8_t v___x_212_; 
v_key_209_ = lean_ctor_get(v_x_207_, 0);
v_value_210_ = lean_ctor_get(v_x_207_, 1);
v_tail_211_ = lean_ctor_get(v_x_207_, 2);
v___x_212_ = lean_level_eq(v_key_209_, v_a_206_);
if (v___x_212_ == 0)
{
v_x_207_ = v_tail_211_;
goto _start;
}
else
{
lean_object* v___x_214_; 
lean_inc(v_value_210_);
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v_value_210_);
return v___x_214_;
}
}
else
{
lean_object* v___x_208_; 
v___x_208_ = lean_box(0);
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg___boxed(lean_object* v_a_215_, lean_object* v_x_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(v_a_215_, v_x_216_);
lean_dec(v_x_216_);
lean_dec(v_a_215_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(lean_object* v_m_218_, lean_object* v_a_219_){
_start:
{
lean_object* v_buckets_220_; lean_object* v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v___x_224_; uint64_t v_fold_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v_buckets_220_ = lean_ctor_get(v_m_218_, 1);
v___x_221_ = lean_array_get_size(v_buckets_220_);
v___x_222_ = l_Lean_Level_hash(v_a_219_);
v___x_223_ = 32ULL;
v___x_224_ = lean_uint64_shift_right(v___x_222_, v___x_223_);
v_fold_225_ = lean_uint64_xor(v___x_222_, v___x_224_);
v___x_226_ = 16ULL;
v___x_227_ = lean_uint64_shift_right(v_fold_225_, v___x_226_);
v___x_228_ = lean_uint64_xor(v_fold_225_, v___x_227_);
v___x_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = lean_usize_of_nat(v___x_221_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_sub(v___x_230_, v___x_231_);
v___x_233_ = lean_usize_land(v___x_229_, v___x_232_);
v___x_234_ = lean_array_uget_borrowed(v_buckets_220_, v___x_233_);
v___x_235_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(v_a_219_, v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg___boxed(lean_object* v_m_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_m_236_, v_a_237_);
lean_dec(v_a_237_);
lean_dec_ref(v_m_236_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_x_239_, lean_object* v_x_240_){
_start:
{
if (!lean_is_scalar(v_x_240_))
{
lean_object* v_key_241_; lean_object* v_value_242_; lean_object* v_tail_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_266_; 
v_key_241_ = lean_ctor_get(v_x_240_, 0);
v_value_242_ = lean_ctor_get(v_x_240_, 1);
v_tail_243_ = lean_ctor_get(v_x_240_, 2);
v_isSharedCheck_266_ = !lean_is_exclusive(v_x_240_);
if (v_isSharedCheck_266_ == 0)
{
v___x_245_ = v_x_240_;
v_isShared_246_ = v_isSharedCheck_266_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_tail_243_);
lean_inc(v_value_242_);
lean_inc(v_key_241_);
lean_dec(v_x_240_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_266_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_247_; uint64_t v___x_248_; uint64_t v___x_249_; uint64_t v___x_250_; uint64_t v_fold_251_; uint64_t v___x_252_; uint64_t v___x_253_; uint64_t v___x_254_; size_t v___x_255_; size_t v___x_256_; size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_247_ = lean_array_get_size(v_x_239_);
v___x_248_ = l_Lean_Level_hash(v_key_241_);
v___x_249_ = 32ULL;
v___x_250_ = lean_uint64_shift_right(v___x_248_, v___x_249_);
v_fold_251_ = lean_uint64_xor(v___x_248_, v___x_250_);
v___x_252_ = 16ULL;
v___x_253_ = lean_uint64_shift_right(v_fold_251_, v___x_252_);
v___x_254_ = lean_uint64_xor(v_fold_251_, v___x_253_);
v___x_255_ = lean_uint64_to_usize(v___x_254_);
v___x_256_ = lean_usize_of_nat(v___x_247_);
v___x_257_ = ((size_t)1ULL);
v___x_258_ = lean_usize_sub(v___x_256_, v___x_257_);
v___x_259_ = lean_usize_land(v___x_255_, v___x_258_);
v___x_260_ = lean_array_uget_borrowed(v_x_239_, v___x_259_);
lean_inc(v___x_260_);
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 2, v___x_260_);
v___x_262_ = v___x_245_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_key_241_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_value_242_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v___x_260_);
v___x_262_ = v_reuseFailAlloc_265_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v___x_263_; 
v___x_263_ = lean_array_uset(v_x_239_, v___x_259_, v___x_262_);
v_x_239_ = v___x_263_;
v_x_240_ = v_tail_243_;
goto _start;
}
}
}
else
{
return v_x_239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(lean_object* v_i_267_, lean_object* v_source_268_, lean_object* v_target_269_){
_start:
{
lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_270_ = lean_array_get_size(v_source_268_);
v___x_271_ = lean_nat_dec_lt(v_i_267_, v___x_270_);
if (v___x_271_ == 0)
{
lean_dec_ref(v_source_268_);
lean_dec(v_i_267_);
return v_target_269_;
}
else
{
lean_object* v_xs_272_; lean_object* v_es_273_; lean_object* v___x_274_; lean_object* v_source_275_; lean_object* v_target_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v_xs_272_ = lean_ensure_exclusive_array(v_source_268_);
v_es_273_ = lean_array_fget_borrowed(v_xs_272_, v_i_267_);
v___x_274_ = lean_box(0);
v_source_275_ = lean_array_fset_exclusive_no_dec(v_xs_272_, v_i_267_, v___x_274_);
v_target_276_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(v_target_269_, v_es_273_);
v___x_277_ = lean_unsigned_to_nat(1u);
v___x_278_ = lean_nat_add(v_i_267_, v___x_277_);
lean_dec(v_i_267_);
v_i_267_ = v___x_278_;
v_source_268_ = v_source_275_;
v_target_269_ = v_target_276_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(lean_object* v_data_280_){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v_nbuckets_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_281_ = lean_array_get_size(v_data_280_);
v___x_282_ = lean_unsigned_to_nat(2u);
v_nbuckets_283_ = lean_nat_mul(v___x_281_, v___x_282_);
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_box(0);
v___x_286_ = lean_mk_array(v_nbuckets_283_, v___x_285_);
v___x_287_ = lean_array_propagate_mark(v_data_280_, v___x_286_);
v___x_288_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(v___x_284_, v_data_280_, v___x_287_);
return v___x_288_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(lean_object* v_a_289_, lean_object* v_x_290_){
_start:
{
if (!lean_is_scalar(v_x_290_))
{
lean_object* v_key_292_; lean_object* v_tail_293_; uint8_t v___x_294_; 
v_key_292_ = lean_ctor_get(v_x_290_, 0);
v_tail_293_ = lean_ctor_get(v_x_290_, 2);
v___x_294_ = lean_level_eq(v_key_292_, v_a_289_);
if (v___x_294_ == 0)
{
v_x_290_ = v_tail_293_;
goto _start;
}
else
{
return v___x_294_;
}
}
else
{
uint8_t v___x_291_; 
v___x_291_ = 0;
return v___x_291_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg___boxed(lean_object* v_a_296_, lean_object* v_x_297_){
_start:
{
uint8_t v_res_298_; lean_object* v_r_299_; 
v_res_298_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(v_a_296_, v_x_297_);
lean_dec(v_x_297_);
lean_dec(v_a_296_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(lean_object* v_a_300_, lean_object* v_b_301_, lean_object* v_x_302_){
_start:
{
if (!lean_is_scalar(v_x_302_))
{
lean_object* v_key_303_; lean_object* v_value_304_; lean_object* v_tail_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_317_; 
v_key_303_ = lean_ctor_get(v_x_302_, 0);
v_value_304_ = lean_ctor_get(v_x_302_, 1);
v_tail_305_ = lean_ctor_get(v_x_302_, 2);
v_isSharedCheck_317_ = !lean_is_exclusive(v_x_302_);
if (v_isSharedCheck_317_ == 0)
{
v___x_307_ = v_x_302_;
v_isShared_308_ = v_isSharedCheck_317_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_tail_305_);
lean_inc(v_value_304_);
lean_inc(v_key_303_);
lean_dec(v_x_302_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_317_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
uint8_t v___x_309_; 
v___x_309_ = lean_level_eq(v_key_303_, v_a_300_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_310_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(v_a_300_, v_b_301_, v_tail_305_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 2, v___x_310_);
v___x_312_ = v___x_307_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_key_303_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_value_304_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v___x_310_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
else
{
lean_object* v___x_315_; 
lean_dec(v_value_304_);
lean_dec(v_key_303_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 1, v_b_301_);
lean_ctor_set(v___x_307_, 0, v_a_300_);
v___x_315_ = v___x_307_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_a_300_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_b_301_);
lean_ctor_set(v_reuseFailAlloc_316_, 2, v_tail_305_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
}
}
}
}
else
{
lean_dec(v_b_301_);
lean_dec(v_a_300_);
return v_x_302_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(lean_object* v_m_318_, lean_object* v_a_319_, lean_object* v_b_320_){
_start:
{
lean_object* v_size_321_; lean_object* v_buckets_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_365_; 
v_size_321_ = lean_ctor_get(v_m_318_, 0);
v_buckets_322_ = lean_ctor_get(v_m_318_, 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v_m_318_);
if (v_isSharedCheck_365_ == 0)
{
v___x_324_ = v_m_318_;
v_isShared_325_ = v_isSharedCheck_365_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_buckets_322_);
lean_inc(v_size_321_);
lean_dec(v_m_318_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_365_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___x_326_; uint64_t v___x_327_; uint64_t v___x_328_; uint64_t v___x_329_; uint64_t v_fold_330_; uint64_t v___x_331_; uint64_t v___x_332_; uint64_t v___x_333_; size_t v___x_334_; size_t v___x_335_; size_t v___x_336_; size_t v___x_337_; size_t v___x_338_; lean_object* v_bkt_339_; uint8_t v___x_340_; 
v___x_326_ = lean_array_get_size(v_buckets_322_);
v___x_327_ = l_Lean_Level_hash(v_a_319_);
v___x_328_ = 32ULL;
v___x_329_ = lean_uint64_shift_right(v___x_327_, v___x_328_);
v_fold_330_ = lean_uint64_xor(v___x_327_, v___x_329_);
v___x_331_ = 16ULL;
v___x_332_ = lean_uint64_shift_right(v_fold_330_, v___x_331_);
v___x_333_ = lean_uint64_xor(v_fold_330_, v___x_332_);
v___x_334_ = lean_uint64_to_usize(v___x_333_);
v___x_335_ = lean_usize_of_nat(v___x_326_);
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_sub(v___x_335_, v___x_336_);
v___x_338_ = lean_usize_land(v___x_334_, v___x_337_);
v_bkt_339_ = lean_array_uget_borrowed(v_buckets_322_, v___x_338_);
v___x_340_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(v_a_319_, v_bkt_339_);
if (v___x_340_ == 0)
{
lean_object* v___x_341_; lean_object* v_size_x27_342_; lean_object* v___x_343_; lean_object* v_buckets_x27_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_341_ = lean_unsigned_to_nat(1u);
v_size_x27_342_ = lean_nat_add(v_size_321_, v___x_341_);
lean_dec(v_size_321_);
lean_inc(v_bkt_339_);
v___x_343_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_343_, 0, v_a_319_);
lean_ctor_set(v___x_343_, 1, v_b_320_);
lean_ctor_set(v___x_343_, 2, v_bkt_339_);
v_buckets_x27_344_ = lean_array_uset(v_buckets_322_, v___x_338_, v___x_343_);
v___x_345_ = lean_unsigned_to_nat(4u);
v___x_346_ = lean_nat_mul(v_size_x27_342_, v___x_345_);
v___x_347_ = lean_unsigned_to_nat(3u);
v___x_348_ = lean_nat_div(v___x_346_, v___x_347_);
lean_dec(v___x_346_);
v___x_349_ = lean_array_get_size(v_buckets_x27_344_);
v___x_350_ = lean_nat_dec_le(v___x_348_, v___x_349_);
lean_dec(v___x_348_);
if (v___x_350_ == 0)
{
lean_object* v_val_351_; lean_object* v___x_353_; 
v_val_351_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(v_buckets_x27_344_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 1, v_val_351_);
lean_ctor_set(v___x_324_, 0, v_size_x27_342_);
v___x_353_ = v___x_324_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_size_x27_342_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_val_351_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
else
{
lean_object* v___x_356_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 1, v_buckets_x27_344_);
lean_ctor_set(v___x_324_, 0, v_size_x27_342_);
v___x_356_ = v___x_324_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_size_x27_342_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_buckets_x27_344_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
}
else
{
lean_object* v___x_358_; lean_object* v_buckets_x27_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
lean_inc(v_bkt_339_);
v___x_358_ = lean_box(0);
v_buckets_x27_359_ = lean_array_uset(v_buckets_322_, v___x_338_, v___x_358_);
v___x_360_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(v_a_319_, v_b_320_, v_bkt_339_);
v___x_361_ = lean_array_uset(v_buckets_x27_359_, v___x_338_, v___x_360_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 1, v___x_361_);
v___x_363_ = v___x_324_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_size_321_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v___x_361_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___redArg(lean_object* v_x_366_, lean_object* v_a_367_){
_start:
{
switch(lean_obj_tag(v_x_366_))
{
case 0:
{
lean_object* v___x_369_; 
v___x_369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_369_, 0, v_x_366_);
return v___x_369_;
}
case 1:
{
lean_object* v_a_370_; lean_object* v_a_372_; uint8_t v___x_408_; 
v_a_370_ = lean_ctor_get(v_x_366_, 0);
v___x_408_ = l_Lean_Level_hasMVar(v_a_370_);
if (v___x_408_ == 0)
{
uint8_t v___x_409_; 
v___x_409_ = l_Lean_Level_hasParam(v_a_370_);
if (v___x_409_ == 0)
{
lean_inc(v_a_370_);
v_a_372_ = v_a_370_;
goto v___jp_371_;
}
else
{
goto v___jp_379_;
}
}
else
{
goto v___jp_379_;
}
v___jp_371_:
{
size_t v___x_373_; size_t v___x_374_; uint8_t v___x_375_; 
v___x_373_ = lean_ptr_addr(v_a_370_);
v___x_374_ = lean_ptr_addr(v_a_372_);
v___x_375_ = lean_usize_dec_eq(v___x_373_, v___x_374_);
if (v___x_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___x_377_; 
lean_dec_ref_known(v_x_366_, 1);
v___x_376_ = l_Lean_Level_succ___override(v_a_372_);
v___x_377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
return v___x_377_;
}
else
{
lean_object* v___x_378_; 
lean_dec(v_a_372_);
v___x_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_378_, 0, v_x_366_);
return v___x_378_;
}
}
v___jp_379_:
{
lean_object* v___x_380_; lean_object* v_visitedLevel_381_; lean_object* v___x_382_; 
v___x_380_ = lean_st_ref_get(v_a_367_);
v_visitedLevel_381_ = lean_ctor_get(v___x_380_, 0);
lean_inc_ref(v_visitedLevel_381_);
lean_dec(v___x_380_);
v___x_382_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_381_, v_a_370_);
lean_dec_ref(v_visitedLevel_381_);
if (!lean_is_scalar(v___x_382_))
{
lean_object* v_val_407_; 
v_val_407_ = lean_ctor_get(v___x_382_, 0);
lean_inc(v_val_407_);
lean_dec_ref_known(v___x_382_, 1);
v_a_372_ = v_val_407_;
goto v___jp_371_;
}
else
{
lean_object* v___x_383_; 
lean_inc(v_a_370_);
v___x_383_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_370_, v_a_367_);
if (lean_ptr_tag(v___x_383_) == 0)
{
lean_object* v_a_384_; lean_object* v___x_385_; lean_object* v_visitedLevel_386_; lean_object* v_visitedExpr_387_; lean_object* v_levelParams_388_; lean_object* v_nextLevelIdx_389_; lean_object* v_levelArgs_390_; lean_object* v_newLocalDecls_391_; lean_object* v_newLocalDeclsForMVars_392_; lean_object* v_newLetDecls_393_; lean_object* v_nextExprIdx_394_; lean_object* v_exprMVarArgs_395_; lean_object* v_exprFVarArgs_396_; lean_object* v_toProcess_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_406_; 
v_a_384_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_a_384_);
lean_dec_ref_known(v___x_383_, 1);
v___x_385_ = lean_st_ref_take(v_a_367_);
v_visitedLevel_386_ = lean_ctor_get(v___x_385_, 0);
v_visitedExpr_387_ = lean_ctor_get(v___x_385_, 1);
v_levelParams_388_ = lean_ctor_get(v___x_385_, 2);
v_nextLevelIdx_389_ = lean_ctor_get(v___x_385_, 3);
v_levelArgs_390_ = lean_ctor_get(v___x_385_, 4);
v_newLocalDecls_391_ = lean_ctor_get(v___x_385_, 5);
v_newLocalDeclsForMVars_392_ = lean_ctor_get(v___x_385_, 6);
v_newLetDecls_393_ = lean_ctor_get(v___x_385_, 7);
v_nextExprIdx_394_ = lean_ctor_get(v___x_385_, 8);
v_exprMVarArgs_395_ = lean_ctor_get(v___x_385_, 9);
v_exprFVarArgs_396_ = lean_ctor_get(v___x_385_, 10);
v_toProcess_397_ = lean_ctor_get(v___x_385_, 11);
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_406_ == 0)
{
v___x_399_ = v___x_385_;
v_isShared_400_ = v_isSharedCheck_406_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_toProcess_397_);
lean_inc(v_exprFVarArgs_396_);
lean_inc(v_exprMVarArgs_395_);
lean_inc(v_nextExprIdx_394_);
lean_inc(v_newLetDecls_393_);
lean_inc(v_newLocalDeclsForMVars_392_);
lean_inc(v_newLocalDecls_391_);
lean_inc(v_levelArgs_390_);
lean_inc(v_nextLevelIdx_389_);
lean_inc(v_levelParams_388_);
lean_inc(v_visitedExpr_387_);
lean_inc(v_visitedLevel_386_);
lean_dec(v___x_385_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_406_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_401_; lean_object* v___x_403_; 
lean_inc(v_a_384_);
lean_inc(v_a_370_);
v___x_401_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_386_, v_a_370_, v_a_384_);
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 0, v___x_401_);
v___x_403_ = v___x_399_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_401_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_visitedExpr_387_);
lean_ctor_set(v_reuseFailAlloc_405_, 2, v_levelParams_388_);
lean_ctor_set(v_reuseFailAlloc_405_, 3, v_nextLevelIdx_389_);
lean_ctor_set(v_reuseFailAlloc_405_, 4, v_levelArgs_390_);
lean_ctor_set(v_reuseFailAlloc_405_, 5, v_newLocalDecls_391_);
lean_ctor_set(v_reuseFailAlloc_405_, 6, v_newLocalDeclsForMVars_392_);
lean_ctor_set(v_reuseFailAlloc_405_, 7, v_newLetDecls_393_);
lean_ctor_set(v_reuseFailAlloc_405_, 8, v_nextExprIdx_394_);
lean_ctor_set(v_reuseFailAlloc_405_, 9, v_exprMVarArgs_395_);
lean_ctor_set(v_reuseFailAlloc_405_, 10, v_exprFVarArgs_396_);
lean_ctor_set(v_reuseFailAlloc_405_, 11, v_toProcess_397_);
v___x_403_ = v_reuseFailAlloc_405_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
lean_object* v___x_404_; 
v___x_404_ = lean_st_ref_put(v_a_367_, v___x_403_);
v_a_372_ = v_a_384_;
goto v___jp_371_;
}
}
}
else
{
lean_dec_ref_known(v_x_366_, 1);
return v___x_383_;
}
}
}
}
case 2:
{
lean_object* v_a_410_; lean_object* v_a_411_; lean_object* v___y_413_; lean_object* v_a_414_; lean_object* v___y_428_; lean_object* v_a_458_; uint8_t v___x_490_; 
v_a_410_ = lean_ctor_get(v_x_366_, 0);
v_a_411_ = lean_ctor_get(v_x_366_, 1);
v___x_490_ = l_Lean_Level_hasMVar(v_a_410_);
if (v___x_490_ == 0)
{
uint8_t v___x_491_; 
v___x_491_ = l_Lean_Level_hasParam(v_a_410_);
if (v___x_491_ == 0)
{
lean_inc(v_a_410_);
v_a_458_ = v_a_410_;
goto v___jp_457_;
}
else
{
goto v___jp_461_;
}
}
else
{
goto v___jp_461_;
}
v___jp_412_:
{
size_t v___x_415_; size_t v___x_416_; uint8_t v___x_417_; 
v___x_415_ = lean_ptr_addr(v_a_410_);
v___x_416_ = lean_ptr_addr(v___y_413_);
v___x_417_ = lean_usize_dec_eq(v___x_415_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; 
lean_dec_ref_known(v_x_366_, 2);
v___x_418_ = l_Lean_mkLevelMax_x27(v___y_413_, v_a_414_);
v___x_419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
return v___x_419_;
}
else
{
size_t v___x_420_; size_t v___x_421_; uint8_t v___x_422_; 
v___x_420_ = lean_ptr_addr(v_a_411_);
v___x_421_ = lean_ptr_addr(v_a_414_);
v___x_422_ = lean_usize_dec_eq(v___x_420_, v___x_421_);
if (v___x_422_ == 0)
{
lean_object* v___x_423_; lean_object* v___x_424_; 
lean_dec_ref_known(v_x_366_, 2);
v___x_423_ = l_Lean_mkLevelMax_x27(v___y_413_, v_a_414_);
v___x_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
return v___x_424_;
}
else
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = l_Lean_simpLevelMax_x27(v___y_413_, v_a_414_, v_x_366_);
lean_dec_ref_known(v_x_366_, 2);
lean_dec(v_a_414_);
lean_dec(v___y_413_);
v___x_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
return v___x_426_;
}
}
}
v___jp_427_:
{
lean_object* v___x_429_; lean_object* v_visitedLevel_430_; lean_object* v___x_431_; 
v___x_429_ = lean_st_ref_get(v_a_367_);
v_visitedLevel_430_ = lean_ctor_get(v___x_429_, 0);
lean_inc_ref(v_visitedLevel_430_);
lean_dec(v___x_429_);
v___x_431_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_430_, v_a_411_);
lean_dec_ref(v_visitedLevel_430_);
if (!lean_is_scalar(v___x_431_))
{
lean_object* v_val_456_; 
v_val_456_ = lean_ctor_get(v___x_431_, 0);
lean_inc(v_val_456_);
lean_dec_ref_known(v___x_431_, 1);
v___y_413_ = v___y_428_;
v_a_414_ = v_val_456_;
goto v___jp_412_;
}
else
{
lean_object* v___x_432_; 
lean_inc(v_a_411_);
v___x_432_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_411_, v_a_367_);
if (lean_ptr_tag(v___x_432_) == 0)
{
lean_object* v_a_433_; lean_object* v___x_434_; lean_object* v_visitedLevel_435_; lean_object* v_visitedExpr_436_; lean_object* v_levelParams_437_; lean_object* v_nextLevelIdx_438_; lean_object* v_levelArgs_439_; lean_object* v_newLocalDecls_440_; lean_object* v_newLocalDeclsForMVars_441_; lean_object* v_newLetDecls_442_; lean_object* v_nextExprIdx_443_; lean_object* v_exprMVarArgs_444_; lean_object* v_exprFVarArgs_445_; lean_object* v_toProcess_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_455_; 
v_a_433_ = lean_ctor_get(v___x_432_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_432_, 1);
v___x_434_ = lean_st_ref_take(v_a_367_);
v_visitedLevel_435_ = lean_ctor_get(v___x_434_, 0);
v_visitedExpr_436_ = lean_ctor_get(v___x_434_, 1);
v_levelParams_437_ = lean_ctor_get(v___x_434_, 2);
v_nextLevelIdx_438_ = lean_ctor_get(v___x_434_, 3);
v_levelArgs_439_ = lean_ctor_get(v___x_434_, 4);
v_newLocalDecls_440_ = lean_ctor_get(v___x_434_, 5);
v_newLocalDeclsForMVars_441_ = lean_ctor_get(v___x_434_, 6);
v_newLetDecls_442_ = lean_ctor_get(v___x_434_, 7);
v_nextExprIdx_443_ = lean_ctor_get(v___x_434_, 8);
v_exprMVarArgs_444_ = lean_ctor_get(v___x_434_, 9);
v_exprFVarArgs_445_ = lean_ctor_get(v___x_434_, 10);
v_toProcess_446_ = lean_ctor_get(v___x_434_, 11);
v_isSharedCheck_455_ = !lean_is_exclusive(v___x_434_);
if (v_isSharedCheck_455_ == 0)
{
v___x_448_ = v___x_434_;
v_isShared_449_ = v_isSharedCheck_455_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_toProcess_446_);
lean_inc(v_exprFVarArgs_445_);
lean_inc(v_exprMVarArgs_444_);
lean_inc(v_nextExprIdx_443_);
lean_inc(v_newLetDecls_442_);
lean_inc(v_newLocalDeclsForMVars_441_);
lean_inc(v_newLocalDecls_440_);
lean_inc(v_levelArgs_439_);
lean_inc(v_nextLevelIdx_438_);
lean_inc(v_levelParams_437_);
lean_inc(v_visitedExpr_436_);
lean_inc(v_visitedLevel_435_);
lean_dec(v___x_434_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_455_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; lean_object* v___x_452_; 
lean_inc(v_a_433_);
lean_inc(v_a_411_);
v___x_450_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_435_, v_a_411_, v_a_433_);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 0, v___x_450_);
v___x_452_ = v___x_448_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v___x_450_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v_visitedExpr_436_);
lean_ctor_set(v_reuseFailAlloc_454_, 2, v_levelParams_437_);
lean_ctor_set(v_reuseFailAlloc_454_, 3, v_nextLevelIdx_438_);
lean_ctor_set(v_reuseFailAlloc_454_, 4, v_levelArgs_439_);
lean_ctor_set(v_reuseFailAlloc_454_, 5, v_newLocalDecls_440_);
lean_ctor_set(v_reuseFailAlloc_454_, 6, v_newLocalDeclsForMVars_441_);
lean_ctor_set(v_reuseFailAlloc_454_, 7, v_newLetDecls_442_);
lean_ctor_set(v_reuseFailAlloc_454_, 8, v_nextExprIdx_443_);
lean_ctor_set(v_reuseFailAlloc_454_, 9, v_exprMVarArgs_444_);
lean_ctor_set(v_reuseFailAlloc_454_, 10, v_exprFVarArgs_445_);
lean_ctor_set(v_reuseFailAlloc_454_, 11, v_toProcess_446_);
v___x_452_ = v_reuseFailAlloc_454_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
lean_object* v___x_453_; 
v___x_453_ = lean_st_ref_put(v_a_367_, v___x_452_);
v___y_413_ = v___y_428_;
v_a_414_ = v_a_433_;
goto v___jp_412_;
}
}
}
else
{
lean_dec(v___y_428_);
lean_dec_ref_known(v_x_366_, 2);
return v___x_432_;
}
}
}
v___jp_457_:
{
uint8_t v___x_459_; 
v___x_459_ = l_Lean_Level_hasMVar(v_a_411_);
if (v___x_459_ == 0)
{
uint8_t v___x_460_; 
v___x_460_ = l_Lean_Level_hasParam(v_a_411_);
if (v___x_460_ == 0)
{
lean_inc(v_a_411_);
v___y_413_ = v_a_458_;
v_a_414_ = v_a_411_;
goto v___jp_412_;
}
else
{
v___y_428_ = v_a_458_;
goto v___jp_427_;
}
}
else
{
v___y_428_ = v_a_458_;
goto v___jp_427_;
}
}
v___jp_461_:
{
lean_object* v___x_462_; lean_object* v_visitedLevel_463_; lean_object* v___x_464_; 
v___x_462_ = lean_st_ref_get(v_a_367_);
v_visitedLevel_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc_ref(v_visitedLevel_463_);
lean_dec(v___x_462_);
v___x_464_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_463_, v_a_410_);
lean_dec_ref(v_visitedLevel_463_);
if (!lean_is_scalar(v___x_464_))
{
lean_object* v_val_489_; 
v_val_489_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_val_489_);
lean_dec_ref_known(v___x_464_, 1);
v_a_458_ = v_val_489_;
goto v___jp_457_;
}
else
{
lean_object* v___x_465_; 
lean_inc(v_a_410_);
v___x_465_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_410_, v_a_367_);
if (lean_ptr_tag(v___x_465_) == 0)
{
lean_object* v_a_466_; lean_object* v___x_467_; lean_object* v_visitedLevel_468_; lean_object* v_visitedExpr_469_; lean_object* v_levelParams_470_; lean_object* v_nextLevelIdx_471_; lean_object* v_levelArgs_472_; lean_object* v_newLocalDecls_473_; lean_object* v_newLocalDeclsForMVars_474_; lean_object* v_newLetDecls_475_; lean_object* v_nextExprIdx_476_; lean_object* v_exprMVarArgs_477_; lean_object* v_exprFVarArgs_478_; lean_object* v_toProcess_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_488_; 
v_a_466_ = lean_ctor_get(v___x_465_, 0);
lean_inc(v_a_466_);
lean_dec_ref_known(v___x_465_, 1);
v___x_467_ = lean_st_ref_take(v_a_367_);
v_visitedLevel_468_ = lean_ctor_get(v___x_467_, 0);
v_visitedExpr_469_ = lean_ctor_get(v___x_467_, 1);
v_levelParams_470_ = lean_ctor_get(v___x_467_, 2);
v_nextLevelIdx_471_ = lean_ctor_get(v___x_467_, 3);
v_levelArgs_472_ = lean_ctor_get(v___x_467_, 4);
v_newLocalDecls_473_ = lean_ctor_get(v___x_467_, 5);
v_newLocalDeclsForMVars_474_ = lean_ctor_get(v___x_467_, 6);
v_newLetDecls_475_ = lean_ctor_get(v___x_467_, 7);
v_nextExprIdx_476_ = lean_ctor_get(v___x_467_, 8);
v_exprMVarArgs_477_ = lean_ctor_get(v___x_467_, 9);
v_exprFVarArgs_478_ = lean_ctor_get(v___x_467_, 10);
v_toProcess_479_ = lean_ctor_get(v___x_467_, 11);
v_isSharedCheck_488_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_488_ == 0)
{
v___x_481_ = v___x_467_;
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_toProcess_479_);
lean_inc(v_exprFVarArgs_478_);
lean_inc(v_exprMVarArgs_477_);
lean_inc(v_nextExprIdx_476_);
lean_inc(v_newLetDecls_475_);
lean_inc(v_newLocalDeclsForMVars_474_);
lean_inc(v_newLocalDecls_473_);
lean_inc(v_levelArgs_472_);
lean_inc(v_nextLevelIdx_471_);
lean_inc(v_levelParams_470_);
lean_inc(v_visitedExpr_469_);
lean_inc(v_visitedLevel_468_);
lean_dec(v___x_467_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_485_; 
lean_inc(v_a_466_);
lean_inc(v_a_410_);
v___x_483_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_468_, v_a_410_, v_a_466_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 0, v___x_483_);
v___x_485_ = v___x_481_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v_visitedExpr_469_);
lean_ctor_set(v_reuseFailAlloc_487_, 2, v_levelParams_470_);
lean_ctor_set(v_reuseFailAlloc_487_, 3, v_nextLevelIdx_471_);
lean_ctor_set(v_reuseFailAlloc_487_, 4, v_levelArgs_472_);
lean_ctor_set(v_reuseFailAlloc_487_, 5, v_newLocalDecls_473_);
lean_ctor_set(v_reuseFailAlloc_487_, 6, v_newLocalDeclsForMVars_474_);
lean_ctor_set(v_reuseFailAlloc_487_, 7, v_newLetDecls_475_);
lean_ctor_set(v_reuseFailAlloc_487_, 8, v_nextExprIdx_476_);
lean_ctor_set(v_reuseFailAlloc_487_, 9, v_exprMVarArgs_477_);
lean_ctor_set(v_reuseFailAlloc_487_, 10, v_exprFVarArgs_478_);
lean_ctor_set(v_reuseFailAlloc_487_, 11, v_toProcess_479_);
v___x_485_ = v_reuseFailAlloc_487_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
lean_object* v___x_486_; 
v___x_486_ = lean_st_ref_put(v_a_367_, v___x_485_);
v_a_458_ = v_a_466_;
goto v___jp_457_;
}
}
}
else
{
lean_dec_ref_known(v_x_366_, 2);
return v___x_465_;
}
}
}
}
case 3:
{
lean_object* v_a_492_; lean_object* v_a_493_; lean_object* v___y_495_; lean_object* v_a_496_; lean_object* v___y_510_; lean_object* v_a_540_; uint8_t v___x_572_; 
v_a_492_ = lean_ctor_get(v_x_366_, 0);
v_a_493_ = lean_ctor_get(v_x_366_, 1);
v___x_572_ = l_Lean_Level_hasMVar(v_a_492_);
if (v___x_572_ == 0)
{
uint8_t v___x_573_; 
v___x_573_ = l_Lean_Level_hasParam(v_a_492_);
if (v___x_573_ == 0)
{
lean_inc(v_a_492_);
v_a_540_ = v_a_492_;
goto v___jp_539_;
}
else
{
goto v___jp_543_;
}
}
else
{
goto v___jp_543_;
}
v___jp_494_:
{
size_t v___x_497_; size_t v___x_498_; uint8_t v___x_499_; 
v___x_497_ = lean_ptr_addr(v_a_492_);
v___x_498_ = lean_ptr_addr(v___y_495_);
v___x_499_ = lean_usize_dec_eq(v___x_497_, v___x_498_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; 
lean_dec_ref_known(v_x_366_, 2);
v___x_500_ = l_Lean_mkLevelIMax_x27(v___y_495_, v_a_496_);
v___x_501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
return v___x_501_;
}
else
{
size_t v___x_502_; size_t v___x_503_; uint8_t v___x_504_; 
v___x_502_ = lean_ptr_addr(v_a_493_);
v___x_503_ = lean_ptr_addr(v_a_496_);
v___x_504_ = lean_usize_dec_eq(v___x_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; 
lean_dec_ref_known(v_x_366_, 2);
v___x_505_ = l_Lean_mkLevelIMax_x27(v___y_495_, v_a_496_);
v___x_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
return v___x_506_;
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = l_Lean_simpLevelIMax_x27(v___y_495_, v_a_496_, v_x_366_);
lean_dec_ref_known(v_x_366_, 2);
v___x_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
return v___x_508_;
}
}
}
v___jp_509_:
{
lean_object* v___x_511_; lean_object* v_visitedLevel_512_; lean_object* v___x_513_; 
v___x_511_ = lean_st_ref_get(v_a_367_);
v_visitedLevel_512_ = lean_ctor_get(v___x_511_, 0);
lean_inc_ref(v_visitedLevel_512_);
lean_dec(v___x_511_);
v___x_513_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_512_, v_a_493_);
lean_dec_ref(v_visitedLevel_512_);
if (!lean_is_scalar(v___x_513_))
{
lean_object* v_val_538_; 
v_val_538_ = lean_ctor_get(v___x_513_, 0);
lean_inc(v_val_538_);
lean_dec_ref_known(v___x_513_, 1);
v___y_495_ = v___y_510_;
v_a_496_ = v_val_538_;
goto v___jp_494_;
}
else
{
lean_object* v___x_514_; 
lean_inc(v_a_493_);
v___x_514_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_493_, v_a_367_);
if (lean_ptr_tag(v___x_514_) == 0)
{
lean_object* v_a_515_; lean_object* v___x_516_; lean_object* v_visitedLevel_517_; lean_object* v_visitedExpr_518_; lean_object* v_levelParams_519_; lean_object* v_nextLevelIdx_520_; lean_object* v_levelArgs_521_; lean_object* v_newLocalDecls_522_; lean_object* v_newLocalDeclsForMVars_523_; lean_object* v_newLetDecls_524_; lean_object* v_nextExprIdx_525_; lean_object* v_exprMVarArgs_526_; lean_object* v_exprFVarArgs_527_; lean_object* v_toProcess_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_537_; 
v_a_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_a_515_);
lean_dec_ref_known(v___x_514_, 1);
v___x_516_ = lean_st_ref_take(v_a_367_);
v_visitedLevel_517_ = lean_ctor_get(v___x_516_, 0);
v_visitedExpr_518_ = lean_ctor_get(v___x_516_, 1);
v_levelParams_519_ = lean_ctor_get(v___x_516_, 2);
v_nextLevelIdx_520_ = lean_ctor_get(v___x_516_, 3);
v_levelArgs_521_ = lean_ctor_get(v___x_516_, 4);
v_newLocalDecls_522_ = lean_ctor_get(v___x_516_, 5);
v_newLocalDeclsForMVars_523_ = lean_ctor_get(v___x_516_, 6);
v_newLetDecls_524_ = lean_ctor_get(v___x_516_, 7);
v_nextExprIdx_525_ = lean_ctor_get(v___x_516_, 8);
v_exprMVarArgs_526_ = lean_ctor_get(v___x_516_, 9);
v_exprFVarArgs_527_ = lean_ctor_get(v___x_516_, 10);
v_toProcess_528_ = lean_ctor_get(v___x_516_, 11);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_537_ == 0)
{
v___x_530_ = v___x_516_;
v_isShared_531_ = v_isSharedCheck_537_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_toProcess_528_);
lean_inc(v_exprFVarArgs_527_);
lean_inc(v_exprMVarArgs_526_);
lean_inc(v_nextExprIdx_525_);
lean_inc(v_newLetDecls_524_);
lean_inc(v_newLocalDeclsForMVars_523_);
lean_inc(v_newLocalDecls_522_);
lean_inc(v_levelArgs_521_);
lean_inc(v_nextLevelIdx_520_);
lean_inc(v_levelParams_519_);
lean_inc(v_visitedExpr_518_);
lean_inc(v_visitedLevel_517_);
lean_dec(v___x_516_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_537_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_532_; lean_object* v___x_534_; 
lean_inc(v_a_515_);
lean_inc(v_a_493_);
v___x_532_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_517_, v_a_493_, v_a_515_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 0, v___x_532_);
v___x_534_ = v___x_530_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_532_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_visitedExpr_518_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v_levelParams_519_);
lean_ctor_set(v_reuseFailAlloc_536_, 3, v_nextLevelIdx_520_);
lean_ctor_set(v_reuseFailAlloc_536_, 4, v_levelArgs_521_);
lean_ctor_set(v_reuseFailAlloc_536_, 5, v_newLocalDecls_522_);
lean_ctor_set(v_reuseFailAlloc_536_, 6, v_newLocalDeclsForMVars_523_);
lean_ctor_set(v_reuseFailAlloc_536_, 7, v_newLetDecls_524_);
lean_ctor_set(v_reuseFailAlloc_536_, 8, v_nextExprIdx_525_);
lean_ctor_set(v_reuseFailAlloc_536_, 9, v_exprMVarArgs_526_);
lean_ctor_set(v_reuseFailAlloc_536_, 10, v_exprFVarArgs_527_);
lean_ctor_set(v_reuseFailAlloc_536_, 11, v_toProcess_528_);
v___x_534_ = v_reuseFailAlloc_536_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
lean_object* v___x_535_; 
v___x_535_ = lean_st_ref_put(v_a_367_, v___x_534_);
v___y_495_ = v___y_510_;
v_a_496_ = v_a_515_;
goto v___jp_494_;
}
}
}
else
{
lean_dec(v___y_510_);
lean_dec_ref_known(v_x_366_, 2);
return v___x_514_;
}
}
}
v___jp_539_:
{
uint8_t v___x_541_; 
v___x_541_ = l_Lean_Level_hasMVar(v_a_493_);
if (v___x_541_ == 0)
{
uint8_t v___x_542_; 
v___x_542_ = l_Lean_Level_hasParam(v_a_493_);
if (v___x_542_ == 0)
{
lean_inc(v_a_493_);
v___y_495_ = v_a_540_;
v_a_496_ = v_a_493_;
goto v___jp_494_;
}
else
{
v___y_510_ = v_a_540_;
goto v___jp_509_;
}
}
else
{
v___y_510_ = v_a_540_;
goto v___jp_509_;
}
}
v___jp_543_:
{
lean_object* v___x_544_; lean_object* v_visitedLevel_545_; lean_object* v___x_546_; 
v___x_544_ = lean_st_ref_get(v_a_367_);
v_visitedLevel_545_ = lean_ctor_get(v___x_544_, 0);
lean_inc_ref(v_visitedLevel_545_);
lean_dec(v___x_544_);
v___x_546_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_545_, v_a_492_);
lean_dec_ref(v_visitedLevel_545_);
if (!lean_is_scalar(v___x_546_))
{
lean_object* v_val_571_; 
v_val_571_ = lean_ctor_get(v___x_546_, 0);
lean_inc(v_val_571_);
lean_dec_ref_known(v___x_546_, 1);
v_a_540_ = v_val_571_;
goto v___jp_539_;
}
else
{
lean_object* v___x_547_; 
lean_inc(v_a_492_);
v___x_547_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_a_492_, v_a_367_);
if (lean_ptr_tag(v___x_547_) == 0)
{
lean_object* v_a_548_; lean_object* v___x_549_; lean_object* v_visitedLevel_550_; lean_object* v_visitedExpr_551_; lean_object* v_levelParams_552_; lean_object* v_nextLevelIdx_553_; lean_object* v_levelArgs_554_; lean_object* v_newLocalDecls_555_; lean_object* v_newLocalDeclsForMVars_556_; lean_object* v_newLetDecls_557_; lean_object* v_nextExprIdx_558_; lean_object* v_exprMVarArgs_559_; lean_object* v_exprFVarArgs_560_; lean_object* v_toProcess_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_570_; 
v_a_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_a_548_);
lean_dec_ref_known(v___x_547_, 1);
v___x_549_ = lean_st_ref_take(v_a_367_);
v_visitedLevel_550_ = lean_ctor_get(v___x_549_, 0);
v_visitedExpr_551_ = lean_ctor_get(v___x_549_, 1);
v_levelParams_552_ = lean_ctor_get(v___x_549_, 2);
v_nextLevelIdx_553_ = lean_ctor_get(v___x_549_, 3);
v_levelArgs_554_ = lean_ctor_get(v___x_549_, 4);
v_newLocalDecls_555_ = lean_ctor_get(v___x_549_, 5);
v_newLocalDeclsForMVars_556_ = lean_ctor_get(v___x_549_, 6);
v_newLetDecls_557_ = lean_ctor_get(v___x_549_, 7);
v_nextExprIdx_558_ = lean_ctor_get(v___x_549_, 8);
v_exprMVarArgs_559_ = lean_ctor_get(v___x_549_, 9);
v_exprFVarArgs_560_ = lean_ctor_get(v___x_549_, 10);
v_toProcess_561_ = lean_ctor_get(v___x_549_, 11);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_549_);
if (v_isSharedCheck_570_ == 0)
{
v___x_563_ = v___x_549_;
v_isShared_564_ = v_isSharedCheck_570_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_toProcess_561_);
lean_inc(v_exprFVarArgs_560_);
lean_inc(v_exprMVarArgs_559_);
lean_inc(v_nextExprIdx_558_);
lean_inc(v_newLetDecls_557_);
lean_inc(v_newLocalDeclsForMVars_556_);
lean_inc(v_newLocalDecls_555_);
lean_inc(v_levelArgs_554_);
lean_inc(v_nextLevelIdx_553_);
lean_inc(v_levelParams_552_);
lean_inc(v_visitedExpr_551_);
lean_inc(v_visitedLevel_550_);
lean_dec(v___x_549_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_570_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_565_; lean_object* v___x_567_; 
lean_inc(v_a_548_);
lean_inc(v_a_492_);
v___x_565_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_550_, v_a_492_, v_a_548_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 0, v___x_565_);
v___x_567_ = v___x_563_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v_visitedExpr_551_);
lean_ctor_set(v_reuseFailAlloc_569_, 2, v_levelParams_552_);
lean_ctor_set(v_reuseFailAlloc_569_, 3, v_nextLevelIdx_553_);
lean_ctor_set(v_reuseFailAlloc_569_, 4, v_levelArgs_554_);
lean_ctor_set(v_reuseFailAlloc_569_, 5, v_newLocalDecls_555_);
lean_ctor_set(v_reuseFailAlloc_569_, 6, v_newLocalDeclsForMVars_556_);
lean_ctor_set(v_reuseFailAlloc_569_, 7, v_newLetDecls_557_);
lean_ctor_set(v_reuseFailAlloc_569_, 8, v_nextExprIdx_558_);
lean_ctor_set(v_reuseFailAlloc_569_, 9, v_exprMVarArgs_559_);
lean_ctor_set(v_reuseFailAlloc_569_, 10, v_exprFVarArgs_560_);
lean_ctor_set(v_reuseFailAlloc_569_, 11, v_toProcess_561_);
v___x_567_ = v_reuseFailAlloc_569_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_568_; 
v___x_568_ = lean_st_ref_put(v_a_367_, v___x_567_);
v_a_540_ = v_a_548_;
goto v___jp_539_;
}
}
}
else
{
lean_dec_ref_known(v_x_366_, 2);
return v___x_547_;
}
}
}
}
default: 
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_Meta_Closure_mkNewLevelParam___redArg(v_x_366_, v_a_367_);
return v___x_574_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___redArg___boxed(lean_object* v_x_575_, lean_object* v_a_576_, lean_object* v_a_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_x_575_, v_a_576_);
lean_dec(v_a_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux(lean_object* v_x_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_x_579_, v_a_581_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevelAux___boxed(lean_object* v_x_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lean_Meta_Closure_collectLevelAux(v_x_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_);
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1(lean_object* v_00_u03b2_597_, lean_object* v_m_598_, lean_object* v_a_599_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_m_598_, v_a_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___boxed(lean_object* v_00_u03b2_601_, lean_object* v_m_602_, lean_object* v_a_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1(v_00_u03b2_601_, v_m_602_, v_a_603_);
lean_dec(v_a_603_);
lean_dec_ref(v_m_602_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2(lean_object* v_00_u03b2_605_, lean_object* v_m_606_, lean_object* v_a_607_, lean_object* v_b_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_m_606_, v_a_607_, v_b_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1(lean_object* v_00_u03b2_610_, lean_object* v_a_611_, lean_object* v_x_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___redArg(v_a_611_, v_x_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1___boxed(lean_object* v_00_u03b2_614_, lean_object* v_a_615_, lean_object* v_x_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1_spec__1(v_00_u03b2_614_, v_a_615_, v_x_616_);
lean_dec(v_x_616_);
lean_dec(v_a_615_);
return v_res_617_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3(lean_object* v_00_u03b2_618_, lean_object* v_a_619_, lean_object* v_x_620_){
_start:
{
uint8_t v___x_621_; 
v___x_621_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___redArg(v_a_619_, v_x_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3___boxed(lean_object* v_00_u03b2_622_, lean_object* v_a_623_, lean_object* v_x_624_){
_start:
{
uint8_t v_res_625_; lean_object* v_r_626_; 
v_res_625_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__3(v_00_u03b2_622_, v_a_623_, v_x_624_);
lean_dec(v_x_624_);
lean_dec(v_a_623_);
v_r_626_ = lean_box(v_res_625_);
return v_r_626_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4(lean_object* v_00_u03b2_627_, lean_object* v_data_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4___redArg(v_data_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5(lean_object* v_00_u03b2_630_, lean_object* v_a_631_, lean_object* v_b_632_, lean_object* v_x_633_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__5___redArg(v_a_631_, v_b_632_, v_x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_635_, lean_object* v_i_636_, lean_object* v_source_637_, lean_object* v_target_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5___redArg(v_i_636_, v_source_637_, v_target_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_640_, lean_object* v_x_641_, lean_object* v_x_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2_spec__4_spec__5_spec__6___redArg(v_x_641_, v_x_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___redArg(lean_object* v_u_644_, lean_object* v_a_645_){
_start:
{
uint8_t v___x_690_; 
v___x_690_ = l_Lean_Level_hasMVar(v_u_644_);
if (v___x_690_ == 0)
{
uint8_t v___x_691_; 
v___x_691_ = l_Lean_Level_hasParam(v_u_644_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; 
v___x_692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_692_, 0, v_u_644_);
return v___x_692_;
}
else
{
goto v___jp_647_;
}
}
else
{
goto v___jp_647_;
}
v___jp_647_:
{
lean_object* v___x_648_; lean_object* v_visitedLevel_649_; lean_object* v___x_650_; 
v___x_648_ = lean_st_ref_get(v_a_645_);
v_visitedLevel_649_ = lean_ctor_get(v___x_648_, 0);
lean_inc_ref(v_visitedLevel_649_);
lean_dec(v___x_648_);
v___x_650_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectLevelAux_spec__1___redArg(v_visitedLevel_649_, v_u_644_);
lean_dec_ref(v_visitedLevel_649_);
if (!lean_is_scalar(v___x_650_))
{
lean_object* v_val_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_689_; 
lean_dec(v_u_644_);
v_val_682_ = lean_ctor_get(v___x_650_, 0);
v_isSharedCheck_689_ = !lean_is_exclusive(v___x_650_);
if (v_isSharedCheck_689_ == 0)
{
v___x_684_ = v___x_650_;
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_val_682_);
lean_dec(v___x_650_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_687_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set_tag(v___x_684_, 0);
v___x_687_ = v___x_684_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v_val_682_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
else
{
lean_object* v___x_651_; 
lean_inc(v_u_644_);
v___x_651_ = l_Lean_Meta_Closure_collectLevelAux___redArg(v_u_644_, v_a_645_);
if (lean_ptr_tag(v___x_651_) == 0)
{
lean_object* v_a_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_681_; 
v_a_652_ = lean_ctor_get(v___x_651_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_681_ == 0)
{
v___x_654_ = v___x_651_;
v_isShared_655_ = v_isSharedCheck_681_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_a_652_);
lean_dec(v___x_651_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_681_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v_visitedLevel_657_; lean_object* v_visitedExpr_658_; lean_object* v_levelParams_659_; lean_object* v_nextLevelIdx_660_; lean_object* v_levelArgs_661_; lean_object* v_newLocalDecls_662_; lean_object* v_newLocalDeclsForMVars_663_; lean_object* v_newLetDecls_664_; lean_object* v_nextExprIdx_665_; lean_object* v_exprMVarArgs_666_; lean_object* v_exprFVarArgs_667_; lean_object* v_toProcess_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_680_; 
v___x_656_ = lean_st_ref_take(v_a_645_);
v_visitedLevel_657_ = lean_ctor_get(v___x_656_, 0);
v_visitedExpr_658_ = lean_ctor_get(v___x_656_, 1);
v_levelParams_659_ = lean_ctor_get(v___x_656_, 2);
v_nextLevelIdx_660_ = lean_ctor_get(v___x_656_, 3);
v_levelArgs_661_ = lean_ctor_get(v___x_656_, 4);
v_newLocalDecls_662_ = lean_ctor_get(v___x_656_, 5);
v_newLocalDeclsForMVars_663_ = lean_ctor_get(v___x_656_, 6);
v_newLetDecls_664_ = lean_ctor_get(v___x_656_, 7);
v_nextExprIdx_665_ = lean_ctor_get(v___x_656_, 8);
v_exprMVarArgs_666_ = lean_ctor_get(v___x_656_, 9);
v_exprFVarArgs_667_ = lean_ctor_get(v___x_656_, 10);
v_toProcess_668_ = lean_ctor_get(v___x_656_, 11);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_656_);
if (v_isSharedCheck_680_ == 0)
{
v___x_670_ = v___x_656_;
v_isShared_671_ = v_isSharedCheck_680_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_toProcess_668_);
lean_inc(v_exprFVarArgs_667_);
lean_inc(v_exprMVarArgs_666_);
lean_inc(v_nextExprIdx_665_);
lean_inc(v_newLetDecls_664_);
lean_inc(v_newLocalDeclsForMVars_663_);
lean_inc(v_newLocalDecls_662_);
lean_inc(v_levelArgs_661_);
lean_inc(v_nextLevelIdx_660_);
lean_inc(v_levelParams_659_);
lean_inc(v_visitedExpr_658_);
lean_inc(v_visitedLevel_657_);
lean_dec(v___x_656_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_680_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_672_; lean_object* v___x_674_; 
lean_inc(v_a_652_);
v___x_672_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectLevelAux_spec__2___redArg(v_visitedLevel_657_, v_u_644_, v_a_652_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 0, v___x_672_);
v___x_674_ = v___x_670_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_visitedExpr_658_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_levelParams_659_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_nextLevelIdx_660_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v_levelArgs_661_);
lean_ctor_set(v_reuseFailAlloc_679_, 5, v_newLocalDecls_662_);
lean_ctor_set(v_reuseFailAlloc_679_, 6, v_newLocalDeclsForMVars_663_);
lean_ctor_set(v_reuseFailAlloc_679_, 7, v_newLetDecls_664_);
lean_ctor_set(v_reuseFailAlloc_679_, 8, v_nextExprIdx_665_);
lean_ctor_set(v_reuseFailAlloc_679_, 9, v_exprMVarArgs_666_);
lean_ctor_set(v_reuseFailAlloc_679_, 10, v_exprFVarArgs_667_);
lean_ctor_set(v_reuseFailAlloc_679_, 11, v_toProcess_668_);
v___x_674_ = v_reuseFailAlloc_679_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_675_ = lean_st_ref_put(v_a_645_, v___x_674_);
if (v_isShared_655_ == 0)
{
v___x_677_ = v___x_654_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v_a_652_);
v___x_677_ = v_reuseFailAlloc_678_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
return v___x_677_;
}
}
}
}
}
else
{
lean_dec(v_u_644_);
return v___x_651_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___redArg___boxed(lean_object* v_u_693_, lean_object* v_a_694_, lean_object* v_a_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Lean_Meta_Closure_collectLevel___redArg(v_u_693_, v_a_694_);
lean_dec(v_a_694_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel(lean_object* v_u_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_Lean_Meta_Closure_collectLevel___redArg(v_u_697_, v_a_699_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectLevel___boxed(lean_object* v_u_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_Lean_Meta_Closure_collectLevel(v_u_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
lean_dec(v_a_712_);
lean_dec_ref(v_a_711_);
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(lean_object* v_e_715_, lean_object* v___y_716_){
_start:
{
uint8_t v___x_718_; 
v___x_718_ = l_Lean_Expr_hasMVar(v_e_715_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; 
v___x_719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_719_, 0, v_e_715_);
return v___x_719_;
}
else
{
lean_object* v___x_720_; lean_object* v_mctx_721_; lean_object* v___x_722_; lean_object* v_fst_723_; lean_object* v_snd_724_; lean_object* v___x_725_; lean_object* v_cache_726_; lean_object* v_zetaDeltaFVarIds_727_; lean_object* v_postponed_728_; lean_object* v_diag_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_738_; 
v___x_720_ = lean_st_ref_get(v___y_716_);
v_mctx_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc_ref(v_mctx_721_);
lean_dec(v___x_720_);
v___x_722_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_715_, v_mctx_721_);
v_fst_723_ = lean_ctor_get(v___x_722_, 0);
lean_inc(v_fst_723_);
v_snd_724_ = lean_ctor_get(v___x_722_, 1);
lean_inc(v_snd_724_);
lean_dec_ref(v___x_722_);
v___x_725_ = lean_st_ref_take(v___y_716_);
v_cache_726_ = lean_ctor_get(v___x_725_, 1);
v_zetaDeltaFVarIds_727_ = lean_ctor_get(v___x_725_, 2);
v_postponed_728_ = lean_ctor_get(v___x_725_, 3);
v_diag_729_ = lean_ctor_get(v___x_725_, 4);
v_isSharedCheck_738_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_738_ == 0)
{
lean_object* v_unused_739_; 
v_unused_739_ = lean_ctor_get(v___x_725_, 0);
lean_dec(v_unused_739_);
v___x_731_ = v___x_725_;
v_isShared_732_ = v_isSharedCheck_738_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_diag_729_);
lean_inc(v_postponed_728_);
lean_inc(v_zetaDeltaFVarIds_727_);
lean_inc(v_cache_726_);
lean_dec(v___x_725_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_738_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_734_; 
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 0, v_snd_724_);
v___x_734_ = v___x_731_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_snd_724_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_cache_726_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_zetaDeltaFVarIds_727_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v_postponed_728_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v_diag_729_);
v___x_734_ = v_reuseFailAlloc_737_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_st_ref_put(v___y_716_, v___x_734_);
v___x_736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_736_, 0, v_fst_723_);
return v___x_736_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg___boxed(lean_object* v_e_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(v_e_740_, v___y_741_);
lean_dec(v___y_741_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0(lean_object* v_e_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(v_e_744_, v___y_748_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___boxed(lean_object* v_e_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0(v_e_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_);
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_preprocess(lean_object* v_e_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_){
_start:
{
lean_object* v___x_770_; uint8_t v_zetaDelta_771_; 
v___x_770_ = l_Lean_instantiateMVars___at___00Lean_Meta_Closure_preprocess_spec__0___redArg(v_e_762_, v_a_766_);
v_zetaDelta_771_ = lean_ctor_get_uint8(v_a_763_, 0);
if (v_zetaDelta_771_ == 0)
{
uint8_t v_hasLetDecls_772_; 
v_hasLetDecls_772_ = lean_ctor_get_uint8(v_a_763_, 1);
if (v_hasLetDecls_772_ == 0)
{
return v___x_770_;
}
else
{
lean_object* v_a_773_; uint8_t v___x_774_; lean_object* v___x_775_; 
v_a_773_ = lean_ctor_get(v___x_770_, 0);
lean_inc_n(v_a_773_, 2);
lean_dec_ref(v___x_770_);
v___x_774_ = 0;
v___x_775_ = l_Lean_Meta_check(v_a_773_, v___x_774_, v_a_765_, v_a_766_, v_a_767_, v_a_768_);
if (lean_ptr_tag(v___x_775_) == 0)
{
lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_782_ == 0)
{
lean_object* v_unused_783_; 
v_unused_783_ = lean_ctor_get(v___x_775_, 0);
lean_dec(v_unused_783_);
v___x_777_ = v___x_775_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_dec(v___x_775_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v_a_773_);
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_a_773_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
else
{
lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_791_; 
lean_dec(v_a_773_);
v_a_784_ = lean_ctor_get(v___x_775_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_791_ == 0)
{
v___x_786_ = v___x_775_;
v_isShared_787_ = v_isSharedCheck_791_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_dec(v___x_775_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_791_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_789_; 
if (v_isShared_787_ == 0)
{
v___x_789_ = v___x_786_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_a_784_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
}
}
}
else
{
return v___x_770_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_preprocess___boxed(lean_object* v_e_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lean_Meta_Closure_preprocess(v_e_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_, v_a_797_, v_a_798_);
lean_dec(v_a_798_);
lean_dec_ref(v_a_797_);
lean_dec(v_a_796_);
lean_dec_ref(v_a_795_);
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg(lean_object* v_a_804_){
_start:
{
lean_object* v___x_806_; lean_object* v_nextExprIdx_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v_visitedLevel_811_; lean_object* v_visitedExpr_812_; lean_object* v_levelParams_813_; lean_object* v_nextLevelIdx_814_; lean_object* v_levelArgs_815_; lean_object* v_newLocalDecls_816_; lean_object* v_newLocalDeclsForMVars_817_; lean_object* v_newLetDecls_818_; lean_object* v_nextExprIdx_819_; lean_object* v_exprMVarArgs_820_; lean_object* v_exprFVarArgs_821_; lean_object* v_toProcess_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_833_; 
v___x_806_ = lean_st_ref_get(v_a_804_);
v_nextExprIdx_807_ = lean_ctor_get(v___x_806_, 8);
lean_inc(v_nextExprIdx_807_);
lean_dec(v___x_806_);
v___x_808_ = ((lean_object*)(l_Lean_Meta_Closure_mkNextUserName___redArg___closed__1));
v___x_809_ = lean_name_append_index_after(v___x_808_, v_nextExprIdx_807_);
v___x_810_ = lean_st_ref_take(v_a_804_);
v_visitedLevel_811_ = lean_ctor_get(v___x_810_, 0);
v_visitedExpr_812_ = lean_ctor_get(v___x_810_, 1);
v_levelParams_813_ = lean_ctor_get(v___x_810_, 2);
v_nextLevelIdx_814_ = lean_ctor_get(v___x_810_, 3);
v_levelArgs_815_ = lean_ctor_get(v___x_810_, 4);
v_newLocalDecls_816_ = lean_ctor_get(v___x_810_, 5);
v_newLocalDeclsForMVars_817_ = lean_ctor_get(v___x_810_, 6);
v_newLetDecls_818_ = lean_ctor_get(v___x_810_, 7);
v_nextExprIdx_819_ = lean_ctor_get(v___x_810_, 8);
v_exprMVarArgs_820_ = lean_ctor_get(v___x_810_, 9);
v_exprFVarArgs_821_ = lean_ctor_get(v___x_810_, 10);
v_toProcess_822_ = lean_ctor_get(v___x_810_, 11);
v_isSharedCheck_833_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_833_ == 0)
{
v___x_824_ = v___x_810_;
v_isShared_825_ = v_isSharedCheck_833_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_toProcess_822_);
lean_inc(v_exprFVarArgs_821_);
lean_inc(v_exprMVarArgs_820_);
lean_inc(v_nextExprIdx_819_);
lean_inc(v_newLetDecls_818_);
lean_inc(v_newLocalDeclsForMVars_817_);
lean_inc(v_newLocalDecls_816_);
lean_inc(v_levelArgs_815_);
lean_inc(v_nextLevelIdx_814_);
lean_inc(v_levelParams_813_);
lean_inc(v_visitedExpr_812_);
lean_inc(v_visitedLevel_811_);
lean_dec(v___x_810_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_833_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_829_; 
v___x_826_ = lean_unsigned_to_nat(1u);
v___x_827_ = lean_nat_add(v_nextExprIdx_819_, v___x_826_);
lean_dec(v_nextExprIdx_819_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 8, v___x_827_);
v___x_829_ = v___x_824_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_visitedLevel_811_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_visitedExpr_812_);
lean_ctor_set(v_reuseFailAlloc_832_, 2, v_levelParams_813_);
lean_ctor_set(v_reuseFailAlloc_832_, 3, v_nextLevelIdx_814_);
lean_ctor_set(v_reuseFailAlloc_832_, 4, v_levelArgs_815_);
lean_ctor_set(v_reuseFailAlloc_832_, 5, v_newLocalDecls_816_);
lean_ctor_set(v_reuseFailAlloc_832_, 6, v_newLocalDeclsForMVars_817_);
lean_ctor_set(v_reuseFailAlloc_832_, 7, v_newLetDecls_818_);
lean_ctor_set(v_reuseFailAlloc_832_, 8, v___x_827_);
lean_ctor_set(v_reuseFailAlloc_832_, 9, v_exprMVarArgs_820_);
lean_ctor_set(v_reuseFailAlloc_832_, 10, v_exprFVarArgs_821_);
lean_ctor_set(v_reuseFailAlloc_832_, 11, v_toProcess_822_);
v___x_829_ = v_reuseFailAlloc_832_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = lean_st_ref_put(v_a_804_, v___x_829_);
v___x_831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_809_);
return v___x_831_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___redArg___boxed(lean_object* v_a_834_, lean_object* v_a_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_Lean_Meta_Closure_mkNextUserName___redArg(v_a_834_);
lean_dec(v_a_834_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName(lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l_Lean_Meta_Closure_mkNextUserName___redArg(v_a_838_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkNextUserName___boxed(lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l_Lean_Meta_Closure_mkNextUserName(v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec(v_a_846_);
lean_dec_ref(v_a_845_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___redArg(lean_object* v_elem_853_, lean_object* v_a_854_){
_start:
{
lean_object* v___x_856_; lean_object* v_visitedLevel_857_; lean_object* v_visitedExpr_858_; lean_object* v_levelParams_859_; lean_object* v_nextLevelIdx_860_; lean_object* v_levelArgs_861_; lean_object* v_newLocalDecls_862_; lean_object* v_newLocalDeclsForMVars_863_; lean_object* v_newLetDecls_864_; lean_object* v_nextExprIdx_865_; lean_object* v_exprMVarArgs_866_; lean_object* v_exprFVarArgs_867_; lean_object* v_toProcess_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_879_; 
v___x_856_ = lean_st_ref_take(v_a_854_);
v_visitedLevel_857_ = lean_ctor_get(v___x_856_, 0);
v_visitedExpr_858_ = lean_ctor_get(v___x_856_, 1);
v_levelParams_859_ = lean_ctor_get(v___x_856_, 2);
v_nextLevelIdx_860_ = lean_ctor_get(v___x_856_, 3);
v_levelArgs_861_ = lean_ctor_get(v___x_856_, 4);
v_newLocalDecls_862_ = lean_ctor_get(v___x_856_, 5);
v_newLocalDeclsForMVars_863_ = lean_ctor_get(v___x_856_, 6);
v_newLetDecls_864_ = lean_ctor_get(v___x_856_, 7);
v_nextExprIdx_865_ = lean_ctor_get(v___x_856_, 8);
v_exprMVarArgs_866_ = lean_ctor_get(v___x_856_, 9);
v_exprFVarArgs_867_ = lean_ctor_get(v___x_856_, 10);
v_toProcess_868_ = lean_ctor_get(v___x_856_, 11);
v_isSharedCheck_879_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_879_ == 0)
{
v___x_870_ = v___x_856_;
v_isShared_871_ = v_isSharedCheck_879_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_toProcess_868_);
lean_inc(v_exprFVarArgs_867_);
lean_inc(v_exprMVarArgs_866_);
lean_inc(v_nextExprIdx_865_);
lean_inc(v_newLetDecls_864_);
lean_inc(v_newLocalDeclsForMVars_863_);
lean_inc(v_newLocalDecls_862_);
lean_inc(v_levelArgs_861_);
lean_inc(v_nextLevelIdx_860_);
lean_inc(v_levelParams_859_);
lean_inc(v_visitedExpr_858_);
lean_inc(v_visitedLevel_857_);
lean_dec(v___x_856_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_879_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_872_ = lean_box(0);
v___x_873_ = lean_array_push(v_toProcess_868_, v_elem_853_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 11, v___x_873_);
v___x_875_ = v___x_870_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_visitedLevel_857_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_visitedExpr_858_);
lean_ctor_set(v_reuseFailAlloc_878_, 2, v_levelParams_859_);
lean_ctor_set(v_reuseFailAlloc_878_, 3, v_nextLevelIdx_860_);
lean_ctor_set(v_reuseFailAlloc_878_, 4, v_levelArgs_861_);
lean_ctor_set(v_reuseFailAlloc_878_, 5, v_newLocalDecls_862_);
lean_ctor_set(v_reuseFailAlloc_878_, 6, v_newLocalDeclsForMVars_863_);
lean_ctor_set(v_reuseFailAlloc_878_, 7, v_newLetDecls_864_);
lean_ctor_set(v_reuseFailAlloc_878_, 8, v_nextExprIdx_865_);
lean_ctor_set(v_reuseFailAlloc_878_, 9, v_exprMVarArgs_866_);
lean_ctor_set(v_reuseFailAlloc_878_, 10, v_exprFVarArgs_867_);
lean_ctor_set(v_reuseFailAlloc_878_, 11, v___x_873_);
v___x_875_ = v_reuseFailAlloc_878_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_876_ = lean_st_ref_put(v_a_854_, v___x_875_);
v___x_877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_877_, 0, v___x_872_);
return v___x_877_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___redArg___boxed(lean_object* v_elem_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v_res_883_; 
v_res_883_ = l_Lean_Meta_Closure_pushToProcess___redArg(v_elem_880_, v_a_881_);
lean_dec(v_a_881_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess(lean_object* v_elem_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = l_Lean_Meta_Closure_pushToProcess___redArg(v_elem_884_, v_a_886_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushToProcess___boxed(lean_object* v_elem_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_Lean_Meta_Closure_pushToProcess(v_elem_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
lean_dec(v_a_897_);
lean_dec_ref(v_a_896_);
lean_dec(v_a_895_);
lean_dec_ref(v_a_894_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(lean_object* v_mvarId_902_, lean_object* v___y_903_){
_start:
{
lean_object* v___x_905_; lean_object* v_mctx_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_905_ = lean_st_ref_get(v___y_903_);
v_mctx_906_ = lean_ctor_get(v___x_905_, 0);
lean_inc_ref(v_mctx_906_);
lean_dec(v___x_905_);
v___x_907_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_906_, v_mvarId_902_);
lean_dec_ref(v_mctx_906_);
v___x_908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg___boxed(lean_object* v_mvarId_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v_res_912_; 
v_res_912_ = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(v_mvarId_909_, v___y_910_);
lean_dec(v___y_910_);
lean_dec(v_mvarId_909_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4(lean_object* v_mvarId_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(v_mvarId_913_, v___y_917_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___boxed(lean_object* v_mvarId_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
lean_object* v_res_930_; 
v_res_930_ = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4(v_mvarId_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec(v_mvarId_922_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0(lean_object* v_k_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v_b_934_, lean_object* v_c_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
lean_object* v___x_941_; 
lean_inc(v___y_939_);
lean_inc_ref(v___y_938_);
lean_inc(v___y_937_);
lean_inc_ref(v___y_936_);
lean_inc(v___y_933_);
lean_inc_ref(v___y_932_);
v___x_941_ = lean_apply_9(v_k_931_, v_b_934_, v_c_935_, v___y_932_, v___y_933_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, lean_box(0));
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0___boxed(lean_object* v_k_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v_b_945_, lean_object* v_c_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0(v_k_942_, v___y_943_, v___y_944_, v_b_945_, v_c_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
lean_dec(v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec(v___y_948_);
lean_dec_ref(v___y_947_);
lean_dec(v___y_944_);
lean_dec_ref(v___y_943_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(lean_object* v_type_953_, lean_object* v_maxFVars_x3f_954_, lean_object* v_k_955_, uint8_t v_cleanupAnnotations_956_, uint8_t v_whnfType_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v___f_965_; lean_object* v___x_966_; 
lean_inc(v___y_959_);
lean_inc_ref(v___y_958_);
v___f_965_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_965_, 0, v_k_955_);
lean_closure_set(v___f_965_, 1, v___y_958_);
lean_closure_set(v___f_965_, 2, v___y_959_);
v___x_966_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_953_, v_maxFVars_x3f_954_, v___f_965_, v_cleanupAnnotations_956_, v_whnfType_957_, v___y_960_, v___y_961_, v___y_962_, v___y_963_);
if (lean_ptr_tag(v___x_966_) == 0)
{
return v___x_966_;
}
else
{
lean_object* v_a_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_974_; 
v_a_967_ = lean_ctor_get(v___x_966_, 0);
v_isSharedCheck_974_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_974_ == 0)
{
v___x_969_ = v___x_966_;
v_isShared_970_ = v_isSharedCheck_974_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_a_967_);
lean_dec(v___x_966_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_974_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_972_; 
if (v_isShared_970_ == 0)
{
v___x_972_ = v___x_969_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_a_967_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg___boxed(lean_object* v_type_975_, lean_object* v_maxFVars_x3f_976_, lean_object* v_k_977_, lean_object* v_cleanupAnnotations_978_, lean_object* v_whnfType_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_987_; uint8_t v_whnfType_boxed_988_; lean_object* v_res_989_; 
v_cleanupAnnotations_boxed_987_ = lean_unbox(v_cleanupAnnotations_978_);
v_whnfType_boxed_988_ = lean_unbox(v_whnfType_979_);
v_res_989_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(v_type_975_, v_maxFVars_x3f_976_, v_k_977_, v_cleanupAnnotations_boxed_987_, v_whnfType_boxed_988_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_);
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5(lean_object* v_00_u03b1_990_, lean_object* v_type_991_, lean_object* v_maxFVars_x3f_992_, lean_object* v_k_993_, uint8_t v_cleanupAnnotations_994_, uint8_t v_whnfType_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(v_type_991_, v_maxFVars_x3f_992_, v_k_993_, v_cleanupAnnotations_994_, v_whnfType_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___boxed(lean_object* v_00_u03b1_1004_, lean_object* v_type_1005_, lean_object* v_maxFVars_x3f_1006_, lean_object* v_k_1007_, lean_object* v_cleanupAnnotations_1008_, lean_object* v_whnfType_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1017_; uint8_t v_whnfType_boxed_1018_; lean_object* v_res_1019_; 
v_cleanupAnnotations_boxed_1017_ = lean_unbox(v_cleanupAnnotations_1008_);
v_whnfType_boxed_1018_ = lean_unbox(v_whnfType_1009_);
v_res_1019_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5(v_00_u03b1_1004_, v_type_1005_, v_maxFVars_x3f_1006_, v_k_1007_, v_cleanupAnnotations_boxed_1017_, v_whnfType_boxed_1018_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_);
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(lean_object* v_a_1020_, lean_object* v_x_1021_){
_start:
{
if (!lean_is_scalar(v_x_1021_))
{
lean_object* v_key_1023_; lean_object* v_value_1024_; lean_object* v_tail_1025_; uint8_t v___x_1026_; 
v_key_1023_ = lean_ctor_get(v_x_1021_, 0);
v_value_1024_ = lean_ctor_get(v_x_1021_, 1);
v_tail_1025_ = lean_ctor_get(v_x_1021_, 2);
v___x_1026_ = l_Lean_ExprStructEq_beq(v_key_1023_, v_a_1020_);
if (v___x_1026_ == 0)
{
v_x_1021_ = v_tail_1025_;
goto _start;
}
else
{
lean_object* v___x_1028_; 
lean_inc(v_value_1024_);
v___x_1028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1028_, 0, v_value_1024_);
return v___x_1028_;
}
}
else
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_box(0);
return v___x_1022_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg___boxed(lean_object* v_a_1029_, lean_object* v_x_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(v_a_1029_, v_x_1030_);
lean_dec(v_x_1030_);
lean_dec_ref(v_a_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(lean_object* v_m_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v_buckets_1034_; lean_object* v___x_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; uint64_t v_fold_1039_; uint64_t v___x_1040_; uint64_t v___x_1041_; uint64_t v___x_1042_; size_t v___x_1043_; size_t v___x_1044_; size_t v___x_1045_; size_t v___x_1046_; size_t v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v_buckets_1034_ = lean_ctor_get(v_m_1032_, 1);
v___x_1035_ = lean_array_get_size(v_buckets_1034_);
v___x_1036_ = l_Lean_ExprStructEq_hash(v_a_1033_);
v___x_1037_ = 32ULL;
v___x_1038_ = lean_uint64_shift_right(v___x_1036_, v___x_1037_);
v_fold_1039_ = lean_uint64_xor(v___x_1036_, v___x_1038_);
v___x_1040_ = 16ULL;
v___x_1041_ = lean_uint64_shift_right(v_fold_1039_, v___x_1040_);
v___x_1042_ = lean_uint64_xor(v_fold_1039_, v___x_1041_);
v___x_1043_ = lean_uint64_to_usize(v___x_1042_);
v___x_1044_ = lean_usize_of_nat(v___x_1035_);
v___x_1045_ = ((size_t)1ULL);
v___x_1046_ = lean_usize_sub(v___x_1044_, v___x_1045_);
v___x_1047_ = lean_usize_land(v___x_1043_, v___x_1046_);
v___x_1048_ = lean_array_uget_borrowed(v_buckets_1034_, v___x_1047_);
v___x_1049_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(v_a_1033_, v___x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg___boxed(lean_object* v_m_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_m_1050_, v_a_1051_);
lean_dec_ref(v_a_1051_);
lean_dec_ref(v_m_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(lean_object* v_x_1053_, lean_object* v_x_1054_, lean_object* v___y_1055_){
_start:
{
if (!lean_is_scalar(v_x_1053_))
{
lean_object* v_head_1059_; lean_object* v_tail_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1078_; 
v_head_1059_ = lean_ctor_get(v_x_1053_, 0);
v_tail_1060_ = lean_ctor_get(v_x_1053_, 1);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_x_1053_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1062_ = v_x_1053_;
v_isShared_1063_ = v_isSharedCheck_1078_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_tail_1060_);
lean_inc(v_head_1059_);
lean_dec(v_x_1053_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1078_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v___x_1064_; 
v___x_1064_ = l_Lean_Meta_Closure_collectLevel___redArg(v_head_1059_, v___y_1055_);
if (lean_ptr_tag(v___x_1064_) == 0)
{
lean_object* v_a_1065_; lean_object* v___x_1067_; 
v_a_1065_ = lean_ctor_get(v___x_1064_, 0);
lean_inc(v_a_1065_);
lean_dec_ref_known(v___x_1064_, 1);
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 1, v_x_1054_);
lean_ctor_set(v___x_1062_, 0, v_a_1065_);
v___x_1067_ = v___x_1062_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_a_1065_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_x_1054_);
v___x_1067_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
v_x_1053_ = v_tail_1060_;
v_x_1054_ = v___x_1067_;
goto _start;
}
}
else
{
lean_object* v_a_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1077_; 
lean_del_object(v___x_1062_);
lean_dec(v_tail_1060_);
lean_dec(v_x_1054_);
v_a_1070_ = lean_ctor_get(v___x_1064_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___x_1064_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1072_ = v___x_1064_;
v_isShared_1073_ = v_isSharedCheck_1077_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_a_1070_);
lean_dec(v___x_1064_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1077_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1075_; 
if (v_isShared_1073_ == 0)
{
v___x_1075_ = v___x_1072_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_a_1070_);
v___x_1075_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
return v___x_1075_;
}
}
}
}
}
else
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = l_List_reverse___redArg(v_x_1054_);
v___x_1058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg___boxed(lean_object* v_x_1079_, lean_object* v_x_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v_res_1083_; 
v_res_1083_ = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(v_x_1079_, v_x_1080_, v___y_1081_);
lean_dec(v___y_1081_);
return v_res_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(lean_object* v___y_1084_){
_start:
{
lean_object* v___x_1086_; lean_object* v_ngen_1087_; lean_object* v_namePrefix_1088_; lean_object* v_idx_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1119_; 
v___x_1086_ = lean_st_ref_get(v___y_1084_);
v_ngen_1087_ = lean_ctor_get(v___x_1086_, 2);
lean_inc_ref(v_ngen_1087_);
lean_dec(v___x_1086_);
v_namePrefix_1088_ = lean_ctor_get(v_ngen_1087_, 0);
v_idx_1089_ = lean_ctor_get(v_ngen_1087_, 1);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_ngen_1087_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1091_ = v_ngen_1087_;
v_isShared_1092_ = v_isSharedCheck_1119_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_idx_1089_);
lean_inc(v_namePrefix_1088_);
lean_dec(v_ngen_1087_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1119_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v_r_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1097_; 
lean_inc(v_idx_1089_);
lean_inc(v_namePrefix_1088_);
v_r_1093_ = l_Lean_Name_num___override(v_namePrefix_1088_, v_idx_1089_);
v___x_1094_ = lean_unsigned_to_nat(1u);
v___x_1095_ = lean_nat_add(v_idx_1089_, v___x_1094_);
lean_dec(v_idx_1089_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 1, v___x_1095_);
v___x_1097_ = v___x_1091_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_namePrefix_1088_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v___x_1095_);
v___x_1097_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1098_; lean_object* v_env_1099_; lean_object* v_nextMacroScope_1100_; lean_object* v_auxDeclNGen_1101_; lean_object* v_traceState_1102_; lean_object* v_cache_1103_; lean_object* v_recordedDeps_1104_; lean_object* v_messages_1105_; lean_object* v_infoState_1106_; lean_object* v_snapshotTasks_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1116_; 
v___x_1098_ = lean_st_ref_take(v___y_1084_);
v_env_1099_ = lean_ctor_get(v___x_1098_, 0);
v_nextMacroScope_1100_ = lean_ctor_get(v___x_1098_, 1);
v_auxDeclNGen_1101_ = lean_ctor_get(v___x_1098_, 3);
v_traceState_1102_ = lean_ctor_get(v___x_1098_, 4);
v_cache_1103_ = lean_ctor_get(v___x_1098_, 5);
v_recordedDeps_1104_ = lean_ctor_get(v___x_1098_, 6);
v_messages_1105_ = lean_ctor_get(v___x_1098_, 7);
v_infoState_1106_ = lean_ctor_get(v___x_1098_, 8);
v_snapshotTasks_1107_ = lean_ctor_get(v___x_1098_, 9);
v_isSharedCheck_1116_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1116_ == 0)
{
lean_object* v_unused_1117_; 
v_unused_1117_ = lean_ctor_get(v___x_1098_, 2);
lean_dec(v_unused_1117_);
v___x_1109_ = v___x_1098_;
v_isShared_1110_ = v_isSharedCheck_1116_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_snapshotTasks_1107_);
lean_inc(v_infoState_1106_);
lean_inc(v_messages_1105_);
lean_inc(v_recordedDeps_1104_);
lean_inc(v_cache_1103_);
lean_inc(v_traceState_1102_);
lean_inc(v_auxDeclNGen_1101_);
lean_inc(v_nextMacroScope_1100_);
lean_inc(v_env_1099_);
lean_dec(v___x_1098_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1116_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v___x_1112_; 
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 2, v___x_1097_);
v___x_1112_ = v___x_1109_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_env_1099_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_nextMacroScope_1100_);
lean_ctor_set(v_reuseFailAlloc_1115_, 2, v___x_1097_);
lean_ctor_set(v_reuseFailAlloc_1115_, 3, v_auxDeclNGen_1101_);
lean_ctor_set(v_reuseFailAlloc_1115_, 4, v_traceState_1102_);
lean_ctor_set(v_reuseFailAlloc_1115_, 5, v_cache_1103_);
lean_ctor_set(v_reuseFailAlloc_1115_, 6, v_recordedDeps_1104_);
lean_ctor_set(v_reuseFailAlloc_1115_, 7, v_messages_1105_);
lean_ctor_set(v_reuseFailAlloc_1115_, 8, v_infoState_1106_);
lean_ctor_set(v_reuseFailAlloc_1115_, 9, v_snapshotTasks_1107_);
v___x_1112_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = lean_st_ref_put(v___y_1084_, v___x_1112_);
v___x_1114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1114_, 0, v_r_1093_);
return v___x_1114_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg___boxed(lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(v___y_1120_);
lean_dec(v___y_1120_);
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v___x_1130_; lean_object* v_a_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1138_; 
v___x_1130_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(v___y_1128_);
v_a_1131_ = lean_ctor_get(v___x_1130_, 0);
v_isSharedCheck_1138_ = !lean_is_exclusive(v___x_1130_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1133_ = v___x_1130_;
v_isShared_1134_ = v_isSharedCheck_1138_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_a_1131_);
lean_dec(v___x_1130_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1138_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___x_1136_; 
if (v_isShared_1134_ == 0)
{
v___x_1136_ = v___x_1133_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_a_1131_);
v___x_1136_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
return v___x_1136_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3___boxed(lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__1(lean_object* v_e_1147_, lean_object* v_args_1148_, lean_object* v_x_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v___x_1157_; uint8_t v___x_1158_; uint8_t v___x_1159_; uint8_t v___x_1160_; lean_object* v___x_1161_; 
v___x_1157_ = l_Lean_mkAppN(v_e_1147_, v_args_1148_);
v___x_1158_ = 0;
v___x_1159_ = 1;
v___x_1160_ = 1;
v___x_1161_ = l_Lean_Meta_mkLambdaFVars(v_args_1148_, v___x_1157_, v___x_1158_, v___x_1159_, v___x_1158_, v___x_1159_, v___x_1160_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__1___boxed(lean_object* v_e_1162_, lean_object* v_args_1163_, lean_object* v_x_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_Lean_Meta_Closure_collectExprAux___lam__1(v_e_1162_, v_args_1163_, v_x_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec_ref(v_x_1164_);
lean_dec_ref(v_args_1163_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(lean_object* v_x_1173_, lean_object* v_x_1174_){
_start:
{
if (!lean_is_scalar(v_x_1174_))
{
lean_object* v_key_1175_; lean_object* v_value_1176_; lean_object* v_tail_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1200_; 
v_key_1175_ = lean_ctor_get(v_x_1174_, 0);
v_value_1176_ = lean_ctor_get(v_x_1174_, 1);
v_tail_1177_ = lean_ctor_get(v_x_1174_, 2);
v_isSharedCheck_1200_ = !lean_is_exclusive(v_x_1174_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1179_ = v_x_1174_;
v_isShared_1180_ = v_isSharedCheck_1200_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_tail_1177_);
lean_inc(v_value_1176_);
lean_inc(v_key_1175_);
lean_dec(v_x_1174_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1200_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1181_; uint64_t v___x_1182_; uint64_t v___x_1183_; uint64_t v___x_1184_; uint64_t v_fold_1185_; uint64_t v___x_1186_; uint64_t v___x_1187_; uint64_t v___x_1188_; size_t v___x_1189_; size_t v___x_1190_; size_t v___x_1191_; size_t v___x_1192_; size_t v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1196_; 
v___x_1181_ = lean_array_get_size(v_x_1173_);
v___x_1182_ = l_Lean_ExprStructEq_hash(v_key_1175_);
v___x_1183_ = 32ULL;
v___x_1184_ = lean_uint64_shift_right(v___x_1182_, v___x_1183_);
v_fold_1185_ = lean_uint64_xor(v___x_1182_, v___x_1184_);
v___x_1186_ = 16ULL;
v___x_1187_ = lean_uint64_shift_right(v_fold_1185_, v___x_1186_);
v___x_1188_ = lean_uint64_xor(v_fold_1185_, v___x_1187_);
v___x_1189_ = lean_uint64_to_usize(v___x_1188_);
v___x_1190_ = lean_usize_of_nat(v___x_1181_);
v___x_1191_ = ((size_t)1ULL);
v___x_1192_ = lean_usize_sub(v___x_1190_, v___x_1191_);
v___x_1193_ = lean_usize_land(v___x_1189_, v___x_1192_);
v___x_1194_ = lean_array_uget_borrowed(v_x_1173_, v___x_1193_);
lean_inc(v___x_1194_);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 2, v___x_1194_);
v___x_1196_ = v___x_1179_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_key_1175_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_value_1176_);
lean_ctor_set(v_reuseFailAlloc_1199_, 2, v___x_1194_);
v___x_1196_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
lean_object* v___x_1197_; 
v___x_1197_ = lean_array_uset(v_x_1173_, v___x_1193_, v___x_1196_);
v_x_1173_ = v___x_1197_;
v_x_1174_ = v_tail_1177_;
goto _start;
}
}
}
else
{
return v_x_1173_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(lean_object* v_i_1201_, lean_object* v_source_1202_, lean_object* v_target_1203_){
_start:
{
lean_object* v___x_1204_; uint8_t v___x_1205_; 
v___x_1204_ = lean_array_get_size(v_source_1202_);
v___x_1205_ = lean_nat_dec_lt(v_i_1201_, v___x_1204_);
if (v___x_1205_ == 0)
{
lean_dec_ref(v_source_1202_);
lean_dec(v_i_1201_);
return v_target_1203_;
}
else
{
lean_object* v_xs_1206_; lean_object* v_es_1207_; lean_object* v___x_1208_; lean_object* v_source_1209_; lean_object* v_target_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v_xs_1206_ = lean_ensure_exclusive_array(v_source_1202_);
v_es_1207_ = lean_array_fget_borrowed(v_xs_1206_, v_i_1201_);
v___x_1208_ = lean_box(0);
v_source_1209_ = lean_array_fset_exclusive_no_dec(v_xs_1206_, v_i_1201_, v___x_1208_);
v_target_1210_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(v_target_1203_, v_es_1207_);
v___x_1211_ = lean_unsigned_to_nat(1u);
v___x_1212_ = lean_nat_add(v_i_1201_, v___x_1211_);
lean_dec(v_i_1201_);
v_i_1201_ = v___x_1212_;
v_source_1202_ = v_source_1209_;
v_target_1203_ = v_target_1210_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(lean_object* v_data_1214_){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v_nbuckets_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1215_ = lean_array_get_size(v_data_1214_);
v___x_1216_ = lean_unsigned_to_nat(2u);
v_nbuckets_1217_ = lean_nat_mul(v___x_1215_, v___x_1216_);
v___x_1218_ = lean_unsigned_to_nat(0u);
v___x_1219_ = lean_box(0);
v___x_1220_ = lean_mk_array(v_nbuckets_1217_, v___x_1219_);
v___x_1221_ = lean_array_propagate_mark(v_data_1214_, v___x_1220_);
v___x_1222_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(v___x_1218_, v_data_1214_, v___x_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(lean_object* v_a_1223_, lean_object* v_b_1224_, lean_object* v_x_1225_){
_start:
{
if (!lean_is_scalar(v_x_1225_))
{
lean_object* v_key_1226_; lean_object* v_value_1227_; lean_object* v_tail_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1240_; 
v_key_1226_ = lean_ctor_get(v_x_1225_, 0);
v_value_1227_ = lean_ctor_get(v_x_1225_, 1);
v_tail_1228_ = lean_ctor_get(v_x_1225_, 2);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_x_1225_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1230_ = v_x_1225_;
v_isShared_1231_ = v_isSharedCheck_1240_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_tail_1228_);
lean_inc(v_value_1227_);
lean_inc(v_key_1226_);
lean_dec(v_x_1225_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1240_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
uint8_t v___x_1232_; 
v___x_1232_ = l_Lean_ExprStructEq_beq(v_key_1226_, v_a_1223_);
if (v___x_1232_ == 0)
{
lean_object* v___x_1233_; lean_object* v___x_1235_; 
v___x_1233_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(v_a_1223_, v_b_1224_, v_tail_1228_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 2, v___x_1233_);
v___x_1235_ = v___x_1230_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_key_1226_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_value_1227_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v___x_1233_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
else
{
lean_object* v___x_1238_; 
lean_dec(v_value_1227_);
lean_dec(v_key_1226_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v_b_1224_);
lean_ctor_set(v___x_1230_, 0, v_a_1223_);
v___x_1238_ = v___x_1230_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_a_1223_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_b_1224_);
lean_ctor_set(v_reuseFailAlloc_1239_, 2, v_tail_1228_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
return v___x_1238_;
}
}
}
}
else
{
lean_dec(v_b_1224_);
lean_dec_ref(v_a_1223_);
return v_x_1225_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(lean_object* v_a_1241_, lean_object* v_x_1242_){
_start:
{
if (!lean_is_scalar(v_x_1242_))
{
lean_object* v_key_1244_; lean_object* v_tail_1245_; uint8_t v___x_1246_; 
v_key_1244_ = lean_ctor_get(v_x_1242_, 0);
v_tail_1245_ = lean_ctor_get(v_x_1242_, 2);
v___x_1246_ = l_Lean_ExprStructEq_beq(v_key_1244_, v_a_1241_);
if (v___x_1246_ == 0)
{
v_x_1242_ = v_tail_1245_;
goto _start;
}
else
{
return v___x_1246_;
}
}
else
{
uint8_t v___x_1243_; 
v___x_1243_ = 0;
return v___x_1243_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg___boxed(lean_object* v_a_1248_, lean_object* v_x_1249_){
_start:
{
uint8_t v_res_1250_; lean_object* v_r_1251_; 
v_res_1250_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(v_a_1248_, v_x_1249_);
lean_dec(v_x_1249_);
lean_dec_ref(v_a_1248_);
v_r_1251_ = lean_box(v_res_1250_);
return v_r_1251_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(lean_object* v_m_1252_, lean_object* v_a_1253_, lean_object* v_b_1254_){
_start:
{
lean_object* v_size_1255_; lean_object* v_buckets_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1299_; 
v_size_1255_ = lean_ctor_get(v_m_1252_, 0);
v_buckets_1256_ = lean_ctor_get(v_m_1252_, 1);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_m_1252_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1258_ = v_m_1252_;
v_isShared_1259_ = v_isSharedCheck_1299_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_buckets_1256_);
lean_inc(v_size_1255_);
lean_dec(v_m_1252_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1299_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1260_; uint64_t v___x_1261_; uint64_t v___x_1262_; uint64_t v___x_1263_; uint64_t v_fold_1264_; uint64_t v___x_1265_; uint64_t v___x_1266_; uint64_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; size_t v___x_1271_; size_t v___x_1272_; lean_object* v_bkt_1273_; uint8_t v___x_1274_; 
v___x_1260_ = lean_array_get_size(v_buckets_1256_);
v___x_1261_ = l_Lean_ExprStructEq_hash(v_a_1253_);
v___x_1262_ = 32ULL;
v___x_1263_ = lean_uint64_shift_right(v___x_1261_, v___x_1262_);
v_fold_1264_ = lean_uint64_xor(v___x_1261_, v___x_1263_);
v___x_1265_ = 16ULL;
v___x_1266_ = lean_uint64_shift_right(v_fold_1264_, v___x_1265_);
v___x_1267_ = lean_uint64_xor(v_fold_1264_, v___x_1266_);
v___x_1268_ = lean_uint64_to_usize(v___x_1267_);
v___x_1269_ = lean_usize_of_nat(v___x_1260_);
v___x_1270_ = ((size_t)1ULL);
v___x_1271_ = lean_usize_sub(v___x_1269_, v___x_1270_);
v___x_1272_ = lean_usize_land(v___x_1268_, v___x_1271_);
v_bkt_1273_ = lean_array_uget_borrowed(v_buckets_1256_, v___x_1272_);
v___x_1274_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(v_a_1253_, v_bkt_1273_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; lean_object* v_size_x27_1276_; lean_object* v___x_1277_; lean_object* v_buckets_x27_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; 
v___x_1275_ = lean_unsigned_to_nat(1u);
v_size_x27_1276_ = lean_nat_add(v_size_1255_, v___x_1275_);
lean_dec(v_size_1255_);
lean_inc(v_bkt_1273_);
v___x_1277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1277_, 0, v_a_1253_);
lean_ctor_set(v___x_1277_, 1, v_b_1254_);
lean_ctor_set(v___x_1277_, 2, v_bkt_1273_);
v_buckets_x27_1278_ = lean_array_uset(v_buckets_1256_, v___x_1272_, v___x_1277_);
v___x_1279_ = lean_unsigned_to_nat(4u);
v___x_1280_ = lean_nat_mul(v_size_x27_1276_, v___x_1279_);
v___x_1281_ = lean_unsigned_to_nat(3u);
v___x_1282_ = lean_nat_div(v___x_1280_, v___x_1281_);
lean_dec(v___x_1280_);
v___x_1283_ = lean_array_get_size(v_buckets_x27_1278_);
v___x_1284_ = lean_nat_dec_le(v___x_1282_, v___x_1283_);
lean_dec(v___x_1282_);
if (v___x_1284_ == 0)
{
lean_object* v_val_1285_; lean_object* v___x_1287_; 
v_val_1285_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(v_buckets_x27_1278_);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 1, v_val_1285_);
lean_ctor_set(v___x_1258_, 0, v_size_x27_1276_);
v___x_1287_ = v___x_1258_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_size_x27_1276_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_val_1285_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
else
{
lean_object* v___x_1290_; 
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 1, v_buckets_x27_1278_);
lean_ctor_set(v___x_1258_, 0, v_size_x27_1276_);
v___x_1290_ = v___x_1258_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_size_x27_1276_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_buckets_x27_1278_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
return v___x_1290_;
}
}
}
else
{
lean_object* v___x_1292_; lean_object* v_buckets_x27_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1297_; 
lean_inc(v_bkt_1273_);
v___x_1292_ = lean_box(0);
v_buckets_x27_1293_ = lean_array_uset(v_buckets_1256_, v___x_1272_, v___x_1292_);
v___x_1294_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(v_a_1253_, v_b_1254_, v_bkt_1273_);
v___x_1295_ = lean_array_uset(v_buckets_x27_1293_, v___x_1272_, v___x_1294_);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 1, v___x_1295_);
v___x_1297_ = v___x_1258_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v_size_1255_);
lean_ctor_set(v_reuseFailAlloc_1298_, 1, v___x_1295_);
v___x_1297_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
return v___x_1297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux(lean_object* v_e_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_){
_start:
{
switch(lean_ptr_tag(v_e_1300_))
{
case 11:
{
lean_object* v_typeName_1308_; lean_object* v_idx_1309_; lean_object* v_struct_1310_; lean_object* v___x_1311_; 
v_typeName_1308_ = lean_ctor_get(v_e_1300_, 0);
v_idx_1309_ = lean_ctor_get(v_e_1300_, 1);
v_struct_1310_ = lean_ctor_get(v_e_1300_, 2);
lean_inc_ref(v_struct_1310_);
v___x_1311_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_struct_1310_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1311_) == 0)
{
lean_object* v_a_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1326_; 
v_a_1312_ = lean_ctor_get(v___x_1311_, 0);
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1326_ == 0)
{
v___x_1314_ = v___x_1311_;
v_isShared_1315_ = v_isSharedCheck_1326_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_a_1312_);
lean_dec(v___x_1311_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1326_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
size_t v___x_1316_; size_t v___x_1317_; uint8_t v___x_1318_; 
v___x_1316_ = lean_ptr_addr(v_struct_1310_);
v___x_1317_ = lean_ptr_addr(v_a_1312_);
v___x_1318_ = lean_usize_dec_eq(v___x_1316_, v___x_1317_);
if (v___x_1318_ == 0)
{
lean_object* v___x_1319_; lean_object* v___x_1321_; 
lean_inc(v_idx_1309_);
lean_inc(v_typeName_1308_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1319_ = l_Lean_Expr_proj___override(v_typeName_1308_, v_idx_1309_, v_a_1312_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 0, v___x_1319_);
v___x_1321_ = v___x_1314_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1319_);
v___x_1321_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
return v___x_1321_;
}
}
else
{
lean_object* v___x_1324_; 
lean_dec(v_a_1312_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 0, v_e_1300_);
v___x_1324_ = v___x_1314_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_e_1300_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_1300_, 3);
return v___x_1311_;
}
}
case 7:
{
lean_object* v_binderName_1327_; lean_object* v_binderType_1328_; lean_object* v_body_1329_; uint8_t v_binderInfo_1330_; lean_object* v___x_1331_; 
v_binderName_1327_ = lean_ctor_get(v_e_1300_, 0);
v_binderType_1328_ = lean_ctor_get(v_e_1300_, 1);
v_body_1329_ = lean_ctor_get(v_e_1300_, 2);
v_binderInfo_1330_ = lean_ctor_get_uint8(v_e_1300_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1328_);
v___x_1331_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_binderType_1328_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1331_) == 0)
{
lean_object* v_a_1332_; lean_object* v___x_1333_; 
v_a_1332_ = lean_ctor_get(v___x_1331_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v___x_1331_, 1);
lean_inc_ref(v_body_1329_);
v___x_1333_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_body_1329_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1333_) == 0)
{
lean_object* v_a_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1360_; 
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1336_ = v___x_1333_;
v_isShared_1337_ = v_isSharedCheck_1360_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_a_1334_);
lean_dec(v___x_1333_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1360_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
size_t v___x_1338_; size_t v___x_1339_; uint8_t v___x_1340_; 
v___x_1338_ = lean_ptr_addr(v_binderType_1328_);
v___x_1339_ = lean_ptr_addr(v_a_1332_);
v___x_1340_ = lean_usize_dec_eq(v___x_1338_, v___x_1339_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; lean_object* v___x_1343_; 
lean_inc(v_binderName_1327_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1341_ = l_Lean_Expr_forallE___override(v_binderName_1327_, v_a_1332_, v_a_1334_, v_binderInfo_1330_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1341_);
v___x_1343_ = v___x_1336_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
else
{
size_t v___x_1345_; size_t v___x_1346_; uint8_t v___x_1347_; 
v___x_1345_ = lean_ptr_addr(v_body_1329_);
v___x_1346_ = lean_ptr_addr(v_a_1334_);
v___x_1347_ = lean_usize_dec_eq(v___x_1345_, v___x_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; lean_object* v___x_1350_; 
lean_inc(v_binderName_1327_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1348_ = l_Lean_Expr_forallE___override(v_binderName_1327_, v_a_1332_, v_a_1334_, v_binderInfo_1330_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1348_);
v___x_1350_ = v___x_1336_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v___x_1348_);
v___x_1350_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
return v___x_1350_;
}
}
else
{
uint8_t v___x_1352_; 
v___x_1352_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1330_, v_binderInfo_1330_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1355_; 
lean_inc(v_binderName_1327_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1353_ = l_Lean_Expr_forallE___override(v_binderName_1327_, v_a_1332_, v_a_1334_, v_binderInfo_1330_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1353_);
v___x_1355_ = v___x_1336_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1353_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
else
{
lean_object* v___x_1358_; 
lean_dec(v_a_1334_);
lean_dec(v_a_1332_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v_e_1300_);
v___x_1358_ = v___x_1336_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_e_1300_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
}
}
}
}
else
{
lean_dec(v_a_1332_);
lean_dec_ref_known(v_e_1300_, 3);
return v___x_1333_;
}
}
else
{
lean_dec_ref_known(v_e_1300_, 3);
return v___x_1331_;
}
}
case 6:
{
lean_object* v_binderName_1361_; lean_object* v_binderType_1362_; lean_object* v_body_1363_; uint8_t v_binderInfo_1364_; lean_object* v___x_1365_; 
v_binderName_1361_ = lean_ctor_get(v_e_1300_, 0);
v_binderType_1362_ = lean_ctor_get(v_e_1300_, 1);
v_body_1363_ = lean_ctor_get(v_e_1300_, 2);
v_binderInfo_1364_ = lean_ctor_get_uint8(v_e_1300_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1362_);
v___x_1365_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_binderType_1362_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1365_) == 0)
{
lean_object* v_a_1366_; lean_object* v___x_1367_; 
v_a_1366_ = lean_ctor_get(v___x_1365_, 0);
lean_inc(v_a_1366_);
lean_dec_ref_known(v___x_1365_, 1);
lean_inc_ref(v_body_1363_);
v___x_1367_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_body_1363_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1367_) == 0)
{
lean_object* v_a_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1394_; 
v_a_1368_ = lean_ctor_get(v___x_1367_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1367_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1370_ = v___x_1367_;
v_isShared_1371_ = v_isSharedCheck_1394_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_a_1368_);
lean_dec(v___x_1367_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1394_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
size_t v___x_1372_; size_t v___x_1373_; uint8_t v___x_1374_; 
v___x_1372_ = lean_ptr_addr(v_binderType_1362_);
v___x_1373_ = lean_ptr_addr(v_a_1366_);
v___x_1374_ = lean_usize_dec_eq(v___x_1372_, v___x_1373_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; lean_object* v___x_1377_; 
lean_inc(v_binderName_1361_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1375_ = l_Lean_Expr_lam___override(v_binderName_1361_, v_a_1366_, v_a_1368_, v_binderInfo_1364_);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 0, v___x_1375_);
v___x_1377_ = v___x_1370_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1375_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
else
{
size_t v___x_1379_; size_t v___x_1380_; uint8_t v___x_1381_; 
v___x_1379_ = lean_ptr_addr(v_body_1363_);
v___x_1380_ = lean_ptr_addr(v_a_1368_);
v___x_1381_ = lean_usize_dec_eq(v___x_1379_, v___x_1380_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; lean_object* v___x_1384_; 
lean_inc(v_binderName_1361_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1382_ = l_Lean_Expr_lam___override(v_binderName_1361_, v_a_1366_, v_a_1368_, v_binderInfo_1364_);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 0, v___x_1382_);
v___x_1384_ = v___x_1370_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___x_1382_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
else
{
uint8_t v___x_1386_; 
v___x_1386_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1364_, v_binderInfo_1364_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1389_; 
lean_inc(v_binderName_1361_);
lean_dec_ref_known(v_e_1300_, 3);
v___x_1387_ = l_Lean_Expr_lam___override(v_binderName_1361_, v_a_1366_, v_a_1368_, v_binderInfo_1364_);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 0, v___x_1387_);
v___x_1389_ = v___x_1370_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v___x_1387_);
v___x_1389_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
return v___x_1389_;
}
}
else
{
lean_object* v___x_1392_; 
lean_dec(v_a_1368_);
lean_dec(v_a_1366_);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 0, v_e_1300_);
v___x_1392_ = v___x_1370_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_e_1300_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
return v___x_1392_;
}
}
}
}
}
}
else
{
lean_dec(v_a_1366_);
lean_dec_ref_known(v_e_1300_, 3);
return v___x_1367_;
}
}
else
{
lean_dec_ref_known(v_e_1300_, 3);
return v___x_1365_;
}
}
case 8:
{
lean_object* v_declName_1395_; lean_object* v_type_1396_; lean_object* v_value_1397_; lean_object* v_body_1398_; uint8_t v_nondep_1399_; lean_object* v___x_1400_; 
v_declName_1395_ = lean_ctor_get(v_e_1300_, 0);
v_type_1396_ = lean_ctor_get(v_e_1300_, 1);
v_value_1397_ = lean_ctor_get(v_e_1300_, 2);
v_body_1398_ = lean_ctor_get(v_e_1300_, 3);
v_nondep_1399_ = lean_ctor_get_uint8(v_e_1300_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1396_);
v___x_1400_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_type_1396_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; lean_object* v___x_1402_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
lean_inc_ref(v_value_1397_);
v___x_1402_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_value_1397_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1402_) == 0)
{
lean_object* v_a_1403_; lean_object* v___x_1404_; 
v_a_1403_ = lean_ctor_get(v___x_1402_, 0);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1402_, 1);
lean_inc_ref(v_body_1398_);
v___x_1404_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_body_1398_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1404_) == 0)
{
lean_object* v_a_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1433_; 
v_a_1405_ = lean_ctor_get(v___x_1404_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1404_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1407_ = v___x_1404_;
v_isShared_1408_ = v_isSharedCheck_1433_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_a_1405_);
lean_dec(v___x_1404_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1433_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
size_t v___x_1409_; size_t v___x_1410_; uint8_t v___x_1411_; 
v___x_1409_ = lean_ptr_addr(v_type_1396_);
v___x_1410_ = lean_ptr_addr(v_a_1401_);
v___x_1411_ = lean_usize_dec_eq(v___x_1409_, v___x_1410_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; lean_object* v___x_1414_; 
lean_inc(v_declName_1395_);
lean_dec_ref_known(v_e_1300_, 4);
v___x_1412_ = l_Lean_Expr_letE___override(v_declName_1395_, v_a_1401_, v_a_1403_, v_a_1405_, v_nondep_1399_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v___x_1412_);
v___x_1414_ = v___x_1407_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1412_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
else
{
size_t v___x_1416_; size_t v___x_1417_; uint8_t v___x_1418_; 
v___x_1416_ = lean_ptr_addr(v_value_1397_);
v___x_1417_ = lean_ptr_addr(v_a_1403_);
v___x_1418_ = lean_usize_dec_eq(v___x_1416_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1421_; 
lean_inc(v_declName_1395_);
lean_dec_ref_known(v_e_1300_, 4);
v___x_1419_ = l_Lean_Expr_letE___override(v_declName_1395_, v_a_1401_, v_a_1403_, v_a_1405_, v_nondep_1399_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v___x_1419_);
v___x_1421_ = v___x_1407_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v___x_1419_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
else
{
size_t v___x_1423_; size_t v___x_1424_; uint8_t v___x_1425_; 
v___x_1423_ = lean_ptr_addr(v_body_1398_);
v___x_1424_ = lean_ptr_addr(v_a_1405_);
v___x_1425_ = lean_usize_dec_eq(v___x_1423_, v___x_1424_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1428_; 
lean_inc(v_declName_1395_);
lean_dec_ref_known(v_e_1300_, 4);
v___x_1426_ = l_Lean_Expr_letE___override(v_declName_1395_, v_a_1401_, v_a_1403_, v_a_1405_, v_nondep_1399_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v___x_1426_);
v___x_1428_ = v___x_1407_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1426_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
else
{
lean_object* v___x_1431_; 
lean_dec(v_a_1405_);
lean_dec(v_a_1403_);
lean_dec(v_a_1401_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v_e_1300_);
v___x_1431_ = v___x_1407_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_e_1300_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
}
}
else
{
lean_dec(v_a_1403_);
lean_dec(v_a_1401_);
lean_dec_ref_known(v_e_1300_, 4);
return v___x_1404_;
}
}
else
{
lean_dec(v_a_1401_);
lean_dec_ref_known(v_e_1300_, 4);
return v___x_1402_;
}
}
else
{
lean_dec_ref_known(v_e_1300_, 4);
return v___x_1400_;
}
}
case 5:
{
lean_object* v_fn_1434_; lean_object* v_arg_1435_; lean_object* v___x_1436_; 
v_fn_1434_ = lean_ctor_get(v_e_1300_, 0);
v_arg_1435_ = lean_ctor_get(v_e_1300_, 1);
lean_inc_ref(v_fn_1434_);
v___x_1436_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_fn_1434_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1436_) == 0)
{
lean_object* v_a_1437_; lean_object* v___x_1438_; 
v_a_1437_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_a_1437_);
lean_dec_ref_known(v___x_1436_, 1);
lean_inc_ref(v_arg_1435_);
v___x_1438_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_arg_1435_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1438_) == 0)
{
lean_object* v_a_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1460_; 
v_a_1439_ = lean_ctor_get(v___x_1438_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1438_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1441_ = v___x_1438_;
v_isShared_1442_ = v_isSharedCheck_1460_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_a_1439_);
lean_dec(v___x_1438_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1460_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
size_t v___x_1443_; size_t v___x_1444_; uint8_t v___x_1445_; 
v___x_1443_ = lean_ptr_addr(v_fn_1434_);
v___x_1444_ = lean_ptr_addr(v_a_1437_);
v___x_1445_ = lean_usize_dec_eq(v___x_1443_, v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; lean_object* v___x_1448_; 
lean_dec_ref_known(v_e_1300_, 2);
v___x_1446_ = l_Lean_Expr_app___override(v_a_1437_, v_a_1439_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v___x_1446_);
v___x_1448_ = v___x_1441_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
return v___x_1448_;
}
}
else
{
size_t v___x_1450_; size_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1450_ = lean_ptr_addr(v_arg_1435_);
v___x_1451_ = lean_ptr_addr(v_a_1439_);
v___x_1452_ = lean_usize_dec_eq(v___x_1450_, v___x_1451_);
if (v___x_1452_ == 0)
{
lean_object* v___x_1453_; lean_object* v___x_1455_; 
lean_dec_ref_known(v_e_1300_, 2);
v___x_1453_ = l_Lean_Expr_app___override(v_a_1437_, v_a_1439_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v___x_1453_);
v___x_1455_ = v___x_1441_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1453_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
else
{
lean_object* v___x_1458_; 
lean_dec(v_a_1439_);
lean_dec(v_a_1437_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v_e_1300_);
v___x_1458_ = v___x_1441_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_e_1300_);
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
else
{
lean_dec(v_a_1437_);
lean_dec_ref_known(v_e_1300_, 2);
return v___x_1438_;
}
}
else
{
lean_dec_ref_known(v_e_1300_, 2);
return v___x_1436_;
}
}
case 10:
{
lean_object* v_data_1461_; lean_object* v_expr_1462_; lean_object* v___x_1463_; 
v_data_1461_ = lean_ctor_get(v_e_1300_, 0);
v_expr_1462_ = lean_ctor_get(v_e_1300_, 1);
lean_inc_ref(v_expr_1462_);
v___x_1463_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_expr_1462_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1478_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1466_ = v___x_1463_;
v_isShared_1467_ = v_isSharedCheck_1478_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1478_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
size_t v___x_1468_; size_t v___x_1469_; uint8_t v___x_1470_; 
v___x_1468_ = lean_ptr_addr(v_expr_1462_);
v___x_1469_ = lean_ptr_addr(v_a_1464_);
v___x_1470_ = lean_usize_dec_eq(v___x_1468_, v___x_1469_);
if (v___x_1470_ == 0)
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
lean_inc(v_data_1461_);
lean_dec_ref_known(v_e_1300_, 2);
v___x_1471_ = l_Lean_Expr_mdata___override(v_data_1461_, v_a_1464_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 0, v___x_1471_);
v___x_1473_ = v___x_1466_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
}
}
else
{
lean_object* v___x_1476_; 
lean_dec(v_a_1464_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 0, v_e_1300_);
v___x_1476_ = v___x_1466_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_e_1300_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_1300_, 2);
return v___x_1463_;
}
}
case 3:
{
lean_object* v_u_1479_; lean_object* v___x_1480_; 
v_u_1479_ = lean_ctor_get(v_e_1300_, 0);
lean_inc(v_u_1479_);
v___x_1480_ = l_Lean_Meta_Closure_collectLevel___redArg(v_u_1479_, v_a_1302_);
if (lean_ptr_tag(v___x_1480_) == 0)
{
lean_object* v_a_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1495_; 
v_a_1481_ = lean_ctor_get(v___x_1480_, 0);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1480_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1483_ = v___x_1480_;
v_isShared_1484_ = v_isSharedCheck_1495_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_a_1481_);
lean_dec(v___x_1480_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1495_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
size_t v___x_1485_; size_t v___x_1486_; uint8_t v___x_1487_; 
v___x_1485_ = lean_ptr_addr(v_u_1479_);
v___x_1486_ = lean_ptr_addr(v_a_1481_);
v___x_1487_ = lean_usize_dec_eq(v___x_1485_, v___x_1486_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; lean_object* v___x_1490_; 
lean_dec_ref_known(v_e_1300_, 1);
v___x_1488_ = l_Lean_Expr_sort___override(v_a_1481_);
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 0, v___x_1488_);
v___x_1490_ = v___x_1483_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1488_);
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
lean_object* v___x_1493_; 
lean_dec(v_a_1481_);
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 0, v_e_1300_);
v___x_1493_ = v___x_1483_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_e_1300_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
}
}
else
{
lean_object* v_a_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1503_; 
lean_dec_ref_known(v_e_1300_, 1);
v_a_1496_ = lean_ctor_get(v___x_1480_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1480_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1498_ = v___x_1480_;
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_a_1496_);
lean_dec(v___x_1480_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1499_ == 0)
{
v___x_1501_ = v___x_1498_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_a_1496_);
v___x_1501_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
return v___x_1501_;
}
}
}
}
case 4:
{
lean_object* v_declName_1504_; lean_object* v_us_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v_declName_1504_ = lean_ctor_get(v_e_1300_, 0);
v_us_1505_ = lean_ctor_get(v_e_1300_, 1);
v___x_1506_ = lean_box(0);
lean_inc(v_us_1505_);
v___x_1507_ = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(v_us_1505_, v___x_1506_, v_a_1302_);
if (lean_ptr_tag(v___x_1507_) == 0)
{
lean_object* v_a_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1520_; 
v_a_1508_ = lean_ctor_get(v___x_1507_, 0);
v_isSharedCheck_1520_ = !lean_is_exclusive(v___x_1507_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1510_ = v___x_1507_;
v_isShared_1511_ = v_isSharedCheck_1520_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_a_1508_);
lean_dec(v___x_1507_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1520_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
uint8_t v___x_1512_; 
v___x_1512_ = l_ptrEqList___redArg(v_us_1505_, v_a_1508_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v___x_1515_; 
lean_inc(v_declName_1504_);
lean_dec_ref_known(v_e_1300_, 2);
v___x_1513_ = l_Lean_Expr_const___override(v_declName_1504_, v_a_1508_);
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 0, v___x_1513_);
v___x_1515_ = v___x_1510_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1513_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
else
{
lean_object* v___x_1518_; 
lean_dec(v_a_1508_);
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 0, v_e_1300_);
v___x_1518_ = v___x_1510_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_e_1300_);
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
else
{
lean_object* v_a_1521_; lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1528_; 
lean_dec_ref_known(v_e_1300_, 2);
v_a_1521_ = lean_ctor_get(v___x_1507_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v___x_1507_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1523_ = v___x_1507_;
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
else
{
lean_inc(v_a_1521_);
lean_dec(v___x_1507_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1526_; 
if (v_isShared_1524_ == 0)
{
v___x_1526_ = v___x_1523_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_a_1521_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_1529_; lean_object* v___f_1530_; lean_object* v___x_1531_; 
v_mvarId_1529_ = lean_ctor_get(v_e_1300_, 0);
lean_inc_ref(v_e_1300_);
v___f_1530_ = lean_alloc_closure((void*)(l_Lean_Meta_Closure_collectExprAux___lam__1___boxed), 10, 1);
lean_closure_set(v___f_1530_, 0, v_e_1300_);
lean_inc(v_mvarId_1529_);
v___x_1531_ = l_Lean_MVarId_getDecl(v_mvarId_1529_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1531_) == 0)
{
lean_object* v_a_1532_; lean_object* v_type_1533_; lean_object* v___x_1534_; 
v_a_1532_ = lean_ctor_get(v___x_1531_, 0);
lean_inc(v_a_1532_);
lean_dec_ref_known(v___x_1531_, 1);
v_type_1533_ = lean_ctor_get(v_a_1532_, 2);
lean_inc_ref_n(v_type_1533_, 2);
lean_dec(v_a_1532_);
v___x_1534_ = l_Lean_Meta_Closure_preprocess(v_type_1533_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1534_) == 0)
{
lean_object* v_a_1535_; lean_object* v___x_1536_; 
v_a_1535_ = lean_ctor_get(v___x_1534_, 0);
lean_inc(v_a_1535_);
lean_dec_ref_known(v___x_1534_, 1);
v___x_1536_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_a_1535_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1536_) == 0)
{
lean_object* v_a_1537_; lean_object* v___x_1538_; 
v_a_1537_ = lean_ctor_get(v___x_1536_, 0);
lean_inc(v_a_1537_);
lean_dec_ref_known(v___x_1536_, 1);
v___x_1538_ = l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1538_) == 0)
{
lean_object* v_a_1539_; lean_object* v___x_1540_; 
v_a_1539_ = lean_ctor_get(v___x_1538_, 0);
lean_inc(v_a_1539_);
lean_dec_ref_known(v___x_1538_, 1);
v___x_1540_ = l_Lean_Meta_Closure_mkNextUserName___redArg(v_a_1302_);
if (lean_ptr_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1602_; 
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1543_ = v___x_1540_;
v_isShared_1544_ = v_isSharedCheck_1602_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_a_1541_);
lean_dec(v___x_1540_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1602_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v_e_x27_1546_; lean_object* v___y_1547_; lean_object* v___x_1579_; 
v___x_1579_ = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__4___redArg(v_mvarId_1529_, v_a_1304_);
if (lean_ptr_tag(v___x_1579_) == 0)
{
lean_object* v_a_1580_; 
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
lean_inc(v_a_1580_);
lean_dec_ref_known(v___x_1579_, 1);
if (lean_obj_tag(v_a_1580_) == 1)
{
lean_object* v_val_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1593_; 
lean_dec_ref_known(v_e_1300_, 1);
v_val_1581_ = lean_ctor_get(v_a_1580_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_a_1580_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1583_ = v_a_1580_;
v_isShared_1584_ = v_isSharedCheck_1593_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_val_1581_);
lean_dec(v_a_1580_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1593_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v_fvars_1585_; lean_object* v___x_1586_; lean_object* v___x_1588_; 
v_fvars_1585_ = lean_ctor_get(v_val_1581_, 0);
lean_inc_ref(v_fvars_1585_);
lean_dec(v_val_1581_);
v___x_1586_ = lean_array_get_size(v_fvars_1585_);
lean_dec_ref(v_fvars_1585_);
if (v_isShared_1584_ == 0)
{
lean_ctor_set(v___x_1583_, 0, v___x_1586_);
v___x_1588_ = v___x_1583_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1586_);
v___x_1588_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
uint8_t v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = 0;
v___x_1590_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_Closure_collectExprAux_spec__5___redArg(v_type_1533_, v___x_1588_, v___f_1530_, v___x_1589_, v___x_1589_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1590_) == 0)
{
lean_object* v_a_1591_; 
v_a_1591_ = lean_ctor_get(v___x_1590_, 0);
lean_inc(v_a_1591_);
lean_dec_ref_known(v___x_1590_, 1);
v_e_x27_1546_ = v_a_1591_;
v___y_1547_ = v_a_1302_;
goto v___jp_1545_;
}
else
{
lean_del_object(v___x_1543_);
lean_dec(v_a_1541_);
lean_dec(v_a_1539_);
lean_dec(v_a_1537_);
return v___x_1590_;
}
}
}
}
else
{
lean_dec(v_a_1580_);
lean_dec_ref(v_type_1533_);
lean_dec_ref(v___f_1530_);
v_e_x27_1546_ = v_e_1300_;
v___y_1547_ = v_a_1302_;
goto v___jp_1545_;
}
}
else
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1601_; 
lean_del_object(v___x_1543_);
lean_dec(v_a_1541_);
lean_dec(v_a_1539_);
lean_dec(v_a_1537_);
lean_dec_ref(v_type_1533_);
lean_dec_ref(v___f_1530_);
lean_dec_ref_known(v_e_1300_, 1);
v_a_1594_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1601_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1596_ = v___x_1579_;
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v___x_1579_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1599_; 
if (v_isShared_1597_ == 0)
{
v___x_1599_ = v___x_1596_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_a_1594_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
}
v___jp_1545_:
{
lean_object* v___x_1548_; lean_object* v_visitedLevel_1549_; lean_object* v_visitedExpr_1550_; lean_object* v_levelParams_1551_; lean_object* v_nextLevelIdx_1552_; lean_object* v_levelArgs_1553_; lean_object* v_newLocalDecls_1554_; lean_object* v_newLocalDeclsForMVars_1555_; lean_object* v_newLetDecls_1556_; lean_object* v_nextExprIdx_1557_; lean_object* v_exprMVarArgs_1558_; lean_object* v_exprFVarArgs_1559_; lean_object* v_toProcess_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1578_; 
v___x_1548_ = lean_st_ref_take(v___y_1547_);
v_visitedLevel_1549_ = lean_ctor_get(v___x_1548_, 0);
v_visitedExpr_1550_ = lean_ctor_get(v___x_1548_, 1);
v_levelParams_1551_ = lean_ctor_get(v___x_1548_, 2);
v_nextLevelIdx_1552_ = lean_ctor_get(v___x_1548_, 3);
v_levelArgs_1553_ = lean_ctor_get(v___x_1548_, 4);
v_newLocalDecls_1554_ = lean_ctor_get(v___x_1548_, 5);
v_newLocalDeclsForMVars_1555_ = lean_ctor_get(v___x_1548_, 6);
v_newLetDecls_1556_ = lean_ctor_get(v___x_1548_, 7);
v_nextExprIdx_1557_ = lean_ctor_get(v___x_1548_, 8);
v_exprMVarArgs_1558_ = lean_ctor_get(v___x_1548_, 9);
v_exprFVarArgs_1559_ = lean_ctor_get(v___x_1548_, 10);
v_toProcess_1560_ = lean_ctor_get(v___x_1548_, 11);
v_isSharedCheck_1578_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1562_ = v___x_1548_;
v_isShared_1563_ = v_isSharedCheck_1578_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_toProcess_1560_);
lean_inc(v_exprFVarArgs_1559_);
lean_inc(v_exprMVarArgs_1558_);
lean_inc(v_nextExprIdx_1557_);
lean_inc(v_newLetDecls_1556_);
lean_inc(v_newLocalDeclsForMVars_1555_);
lean_inc(v_newLocalDecls_1554_);
lean_inc(v_levelArgs_1553_);
lean_inc(v_nextLevelIdx_1552_);
lean_inc(v_levelParams_1551_);
lean_inc(v_visitedExpr_1550_);
lean_inc(v_visitedLevel_1549_);
lean_dec(v___x_1548_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1578_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1564_; uint8_t v___x_1565_; uint8_t v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1571_; 
v___x_1564_ = lean_unsigned_to_nat(0u);
v___x_1565_ = 0;
v___x_1566_ = 0;
lean_inc(v_a_1539_);
v___x_1567_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1567_, 0, v___x_1564_);
lean_ctor_set(v___x_1567_, 1, v_a_1539_);
lean_ctor_set(v___x_1567_, 2, v_a_1541_);
lean_ctor_set(v___x_1567_, 3, v_a_1537_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*4, v___x_1565_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*4 + 1, v___x_1566_);
v___x_1568_ = lean_array_push(v_newLocalDeclsForMVars_1555_, v___x_1567_);
v___x_1569_ = lean_array_push(v_exprMVarArgs_1558_, v_e_x27_1546_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 9, v___x_1569_);
lean_ctor_set(v___x_1562_, 6, v___x_1568_);
v___x_1571_ = v___x_1562_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v_visitedLevel_1549_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_visitedExpr_1550_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v_levelParams_1551_);
lean_ctor_set(v_reuseFailAlloc_1577_, 3, v_nextLevelIdx_1552_);
lean_ctor_set(v_reuseFailAlloc_1577_, 4, v_levelArgs_1553_);
lean_ctor_set(v_reuseFailAlloc_1577_, 5, v_newLocalDecls_1554_);
lean_ctor_set(v_reuseFailAlloc_1577_, 6, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1577_, 7, v_newLetDecls_1556_);
lean_ctor_set(v_reuseFailAlloc_1577_, 8, v_nextExprIdx_1557_);
lean_ctor_set(v_reuseFailAlloc_1577_, 9, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1577_, 10, v_exprFVarArgs_1559_);
lean_ctor_set(v_reuseFailAlloc_1577_, 11, v_toProcess_1560_);
v___x_1571_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1575_; 
v___x_1572_ = lean_st_ref_put(v___y_1547_, v___x_1571_);
v___x_1573_ = l_Lean_mkFVar(v_a_1539_);
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 0, v___x_1573_);
v___x_1575_ = v___x_1543_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1573_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
}
}
else
{
lean_object* v_a_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1610_; 
lean_dec(v_a_1539_);
lean_dec(v_a_1537_);
lean_dec_ref(v_type_1533_);
lean_dec_ref(v___f_1530_);
lean_dec_ref_known(v_e_1300_, 1);
v_a_1603_ = lean_ctor_get(v___x_1540_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1605_ = v___x_1540_;
v_isShared_1606_ = v_isSharedCheck_1610_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_a_1603_);
lean_dec(v___x_1540_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1610_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1608_; 
if (v_isShared_1606_ == 0)
{
v___x_1608_ = v___x_1605_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_a_1603_);
v___x_1608_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
return v___x_1608_;
}
}
}
}
else
{
lean_object* v_a_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1618_; 
lean_dec(v_a_1537_);
lean_dec_ref(v_type_1533_);
lean_dec_ref(v___f_1530_);
lean_dec_ref_known(v_e_1300_, 1);
v_a_1611_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1613_ = v___x_1538_;
v_isShared_1614_ = v_isSharedCheck_1618_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_a_1611_);
lean_dec(v___x_1538_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1618_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
lean_object* v___x_1616_; 
if (v_isShared_1614_ == 0)
{
v___x_1616_ = v___x_1613_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_a_1611_);
v___x_1616_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
return v___x_1616_;
}
}
}
}
else
{
lean_dec_ref(v_type_1533_);
lean_dec_ref(v___f_1530_);
lean_dec_ref_known(v_e_1300_, 1);
return v___x_1536_;
}
}
else
{
lean_dec_ref(v_type_1533_);
lean_dec_ref(v___f_1530_);
lean_dec_ref_known(v_e_1300_, 1);
return v___x_1534_;
}
}
else
{
lean_object* v_a_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1626_; 
lean_dec_ref(v___f_1530_);
lean_dec_ref_known(v_e_1300_, 1);
v_a_1619_ = lean_ctor_get(v___x_1531_, 0);
v_isSharedCheck_1626_ = !lean_is_exclusive(v___x_1531_);
if (v_isSharedCheck_1626_ == 0)
{
v___x_1621_ = v___x_1531_;
v_isShared_1622_ = v_isSharedCheck_1626_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_a_1619_);
lean_dec(v___x_1531_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1626_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
lean_object* v___x_1624_; 
if (v_isShared_1622_ == 0)
{
v___x_1624_ = v___x_1621_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v_a_1619_);
v___x_1624_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
return v___x_1624_;
}
}
}
}
case 1:
{
lean_object* v_fvarId_1627_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; uint8_t v___x_1664_; lean_object* v___x_1665_; 
v_fvarId_1627_ = lean_ctor_get(v_e_1300_, 0);
lean_inc_n(v_fvarId_1627_, 2);
lean_dec_ref_known(v_e_1300_, 1);
v___x_1664_ = 0;
v___x_1665_ = l_Lean_FVarId_getValue_x3f___redArg(v_fvarId_1627_, v___x_1664_, v_a_1303_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1665_) == 0)
{
uint8_t v_zetaDelta_1666_; 
v_zetaDelta_1666_ = lean_ctor_get_uint8(v_a_1301_, 0);
if (v_zetaDelta_1666_ == 1)
{
lean_object* v_a_1667_; 
v_a_1667_ = lean_ctor_get(v___x_1665_, 0);
lean_inc(v_a_1667_);
lean_dec_ref_known(v___x_1665_, 1);
if (lean_obj_tag(v_a_1667_) == 1)
{
lean_object* v_val_1668_; lean_object* v___x_1669_; 
lean_dec(v_fvarId_1627_);
v_val_1668_ = lean_ctor_get(v_a_1667_, 0);
lean_inc(v_val_1668_);
lean_dec_ref_known(v_a_1667_, 1);
v___x_1669_ = l_Lean_Meta_Closure_preprocess(v_val_1668_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
if (lean_ptr_tag(v___x_1669_) == 0)
{
lean_object* v_a_1670_; lean_object* v___x_1671_; 
v_a_1670_ = lean_ctor_get(v___x_1669_, 0);
lean_inc(v_a_1670_);
lean_dec_ref_known(v___x_1669_, 1);
v___x_1671_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_a_1670_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_);
return v___x_1671_;
}
else
{
return v___x_1669_;
}
}
else
{
lean_dec(v_a_1667_);
v___y_1629_ = v_a_1301_;
v___y_1630_ = v_a_1302_;
v___y_1631_ = v_a_1303_;
v___y_1632_ = v_a_1304_;
v___y_1633_ = v_a_1305_;
v___y_1634_ = v_a_1306_;
goto v___jp_1628_;
}
}
else
{
lean_dec_ref_known(v___x_1665_, 1);
v___y_1629_ = v_a_1301_;
v___y_1630_ = v_a_1302_;
v___y_1631_ = v_a_1303_;
v___y_1632_ = v_a_1304_;
v___y_1633_ = v_a_1305_;
v___y_1634_ = v_a_1306_;
goto v___jp_1628_;
}
}
else
{
lean_object* v_a_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1679_; 
lean_dec(v_fvarId_1627_);
v_a_1672_ = lean_ctor_get(v___x_1665_, 0);
v_isSharedCheck_1679_ = !lean_is_exclusive(v___x_1665_);
if (v_isSharedCheck_1679_ == 0)
{
v___x_1674_ = v___x_1665_;
v_isShared_1675_ = v_isSharedCheck_1679_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_a_1672_);
lean_dec(v___x_1665_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1679_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v___x_1677_; 
if (v_isShared_1675_ == 0)
{
v___x_1677_ = v___x_1674_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v_a_1672_);
v___x_1677_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
return v___x_1677_;
}
}
}
v___jp_1628_:
{
lean_object* v___x_1635_; 
v___x_1635_ = l_Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3(v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
if (lean_ptr_tag(v___x_1635_) == 0)
{
lean_object* v_a_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v_a_1636_ = lean_ctor_get(v___x_1635_, 0);
lean_inc_n(v_a_1636_, 2);
lean_dec_ref_known(v___x_1635_, 1);
v___x_1637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1637_, 0, v_fvarId_1627_);
lean_ctor_set(v___x_1637_, 1, v_a_1636_);
v___x_1638_ = l_Lean_Meta_Closure_pushToProcess___redArg(v___x_1637_, v___y_1630_);
if (lean_ptr_tag(v___x_1638_) == 0)
{
lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1646_; 
v_isSharedCheck_1646_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1646_ == 0)
{
lean_object* v_unused_1647_; 
v_unused_1647_ = lean_ctor_get(v___x_1638_, 0);
lean_dec(v_unused_1647_);
v___x_1640_ = v___x_1638_;
v_isShared_1641_ = v_isSharedCheck_1646_;
goto v_resetjp_1639_;
}
else
{
lean_dec(v___x_1638_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1646_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1642_; lean_object* v___x_1644_; 
v___x_1642_ = l_Lean_mkFVar(v_a_1636_);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 0, v___x_1642_);
v___x_1644_ = v___x_1640_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v___x_1642_);
v___x_1644_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return v___x_1644_;
}
}
}
else
{
lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1655_; 
lean_dec(v_a_1636_);
v_a_1648_ = lean_ctor_get(v___x_1638_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1650_ = v___x_1638_;
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_dec(v___x_1638_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1648_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
}
else
{
lean_object* v_a_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1663_; 
lean_dec(v_fvarId_1627_);
v_a_1656_ = lean_ctor_get(v___x_1635_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1635_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1658_ = v___x_1635_;
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_a_1656_);
lean_dec(v___x_1635_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1661_; 
if (v_isShared_1659_ == 0)
{
v___x_1661_ = v___x_1658_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_a_1656_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
}
default: 
{
lean_object* v___x_1680_; 
v___x_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1680_, 0, v_e_1300_);
return v___x_1680_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__0(lean_object* v_e_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
uint8_t v___x_1732_; 
v___x_1732_ = l_Lean_Expr_hasLevelParam(v_e_1681_);
if (v___x_1732_ == 0)
{
uint8_t v___x_1733_; 
v___x_1733_ = l_Lean_Expr_hasFVar(v_e_1681_);
if (v___x_1733_ == 0)
{
uint8_t v___x_1734_; 
v___x_1734_ = l_Lean_Expr_hasMVar(v_e_1681_);
if (v___x_1734_ == 0)
{
lean_object* v___x_1735_; 
v___x_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1735_, 0, v_e_1681_);
return v___x_1735_;
}
else
{
goto v___jp_1689_;
}
}
else
{
goto v___jp_1689_;
}
}
else
{
goto v___jp_1689_;
}
v___jp_1689_:
{
lean_object* v___x_1690_; lean_object* v_visitedExpr_1691_; lean_object* v___x_1692_; 
v___x_1690_ = lean_st_ref_get(v___y_1683_);
v_visitedExpr_1691_ = lean_ctor_get(v___x_1690_, 1);
lean_inc_ref(v_visitedExpr_1691_);
lean_dec(v___x_1690_);
v___x_1692_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_visitedExpr_1691_, v_e_1681_);
lean_dec_ref(v_visitedExpr_1691_);
if (!lean_is_scalar(v___x_1692_))
{
lean_object* v_val_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1731_; 
lean_dec_ref(v_e_1681_);
v_val_1724_ = lean_ctor_get(v___x_1692_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v___x_1692_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1726_ = v___x_1692_;
v_isShared_1727_ = v_isSharedCheck_1731_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_val_1724_);
lean_dec(v___x_1692_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1731_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1729_; 
if (v_isShared_1727_ == 0)
{
lean_ctor_set_tag(v___x_1726_, 0);
v___x_1729_ = v___x_1726_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_val_1724_);
v___x_1729_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
return v___x_1729_;
}
}
}
else
{
lean_object* v___x_1693_; 
lean_inc_ref(v_e_1681_);
v___x_1693_ = l_Lean_Meta_Closure_collectExprAux(v_e_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
if (lean_ptr_tag(v___x_1693_) == 0)
{
lean_object* v_a_1694_; lean_object* v___x_1696_; uint8_t v_isShared_1697_; uint8_t v_isSharedCheck_1723_; 
v_a_1694_ = lean_ctor_get(v___x_1693_, 0);
v_isSharedCheck_1723_ = !lean_is_exclusive(v___x_1693_);
if (v_isSharedCheck_1723_ == 0)
{
v___x_1696_ = v___x_1693_;
v_isShared_1697_ = v_isSharedCheck_1723_;
goto v_resetjp_1695_;
}
else
{
lean_inc(v_a_1694_);
lean_dec(v___x_1693_);
v___x_1696_ = lean_box(0);
v_isShared_1697_ = v_isSharedCheck_1723_;
goto v_resetjp_1695_;
}
v_resetjp_1695_:
{
lean_object* v___x_1698_; lean_object* v_visitedLevel_1699_; lean_object* v_visitedExpr_1700_; lean_object* v_levelParams_1701_; lean_object* v_nextLevelIdx_1702_; lean_object* v_levelArgs_1703_; lean_object* v_newLocalDecls_1704_; lean_object* v_newLocalDeclsForMVars_1705_; lean_object* v_newLetDecls_1706_; lean_object* v_nextExprIdx_1707_; lean_object* v_exprMVarArgs_1708_; lean_object* v_exprFVarArgs_1709_; lean_object* v_toProcess_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1722_; 
v___x_1698_ = lean_st_ref_take(v___y_1683_);
v_visitedLevel_1699_ = lean_ctor_get(v___x_1698_, 0);
v_visitedExpr_1700_ = lean_ctor_get(v___x_1698_, 1);
v_levelParams_1701_ = lean_ctor_get(v___x_1698_, 2);
v_nextLevelIdx_1702_ = lean_ctor_get(v___x_1698_, 3);
v_levelArgs_1703_ = lean_ctor_get(v___x_1698_, 4);
v_newLocalDecls_1704_ = lean_ctor_get(v___x_1698_, 5);
v_newLocalDeclsForMVars_1705_ = lean_ctor_get(v___x_1698_, 6);
v_newLetDecls_1706_ = lean_ctor_get(v___x_1698_, 7);
v_nextExprIdx_1707_ = lean_ctor_get(v___x_1698_, 8);
v_exprMVarArgs_1708_ = lean_ctor_get(v___x_1698_, 9);
v_exprFVarArgs_1709_ = lean_ctor_get(v___x_1698_, 10);
v_toProcess_1710_ = lean_ctor_get(v___x_1698_, 11);
v_isSharedCheck_1722_ = !lean_is_exclusive(v___x_1698_);
if (v_isSharedCheck_1722_ == 0)
{
v___x_1712_ = v___x_1698_;
v_isShared_1713_ = v_isSharedCheck_1722_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_toProcess_1710_);
lean_inc(v_exprFVarArgs_1709_);
lean_inc(v_exprMVarArgs_1708_);
lean_inc(v_nextExprIdx_1707_);
lean_inc(v_newLetDecls_1706_);
lean_inc(v_newLocalDeclsForMVars_1705_);
lean_inc(v_newLocalDecls_1704_);
lean_inc(v_levelArgs_1703_);
lean_inc(v_nextLevelIdx_1702_);
lean_inc(v_levelParams_1701_);
lean_inc(v_visitedExpr_1700_);
lean_inc(v_visitedLevel_1699_);
lean_dec(v___x_1698_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1722_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1714_; lean_object* v___x_1716_; 
lean_inc(v_a_1694_);
v___x_1714_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(v_visitedExpr_1700_, v_e_1681_, v_a_1694_);
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 1, v___x_1714_);
v___x_1716_ = v___x_1712_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v_visitedLevel_1699_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v___x_1714_);
lean_ctor_set(v_reuseFailAlloc_1721_, 2, v_levelParams_1701_);
lean_ctor_set(v_reuseFailAlloc_1721_, 3, v_nextLevelIdx_1702_);
lean_ctor_set(v_reuseFailAlloc_1721_, 4, v_levelArgs_1703_);
lean_ctor_set(v_reuseFailAlloc_1721_, 5, v_newLocalDecls_1704_);
lean_ctor_set(v_reuseFailAlloc_1721_, 6, v_newLocalDeclsForMVars_1705_);
lean_ctor_set(v_reuseFailAlloc_1721_, 7, v_newLetDecls_1706_);
lean_ctor_set(v_reuseFailAlloc_1721_, 8, v_nextExprIdx_1707_);
lean_ctor_set(v_reuseFailAlloc_1721_, 9, v_exprMVarArgs_1708_);
lean_ctor_set(v_reuseFailAlloc_1721_, 10, v_exprFVarArgs_1709_);
lean_ctor_set(v_reuseFailAlloc_1721_, 11, v_toProcess_1710_);
v___x_1716_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_object* v___x_1717_; lean_object* v___x_1719_; 
v___x_1717_ = lean_st_ref_put(v___y_1683_, v___x_1716_);
if (v_isShared_1697_ == 0)
{
v___x_1719_ = v___x_1696_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_a_1694_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1681_);
return v___x_1693_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___lam__0___boxed(lean_object* v_e_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Lean_Meta_Closure_collectExprAux___lam__0(v_e_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExprAux___boxed(lean_object* v_e_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l_Lean_Meta_Closure_collectExprAux(v_e_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_);
lean_dec(v_a_1751_);
lean_dec_ref(v_a_1750_);
lean_dec(v_a_1749_);
lean_dec_ref(v_a_1748_);
lean_dec(v_a_1747_);
lean_dec_ref(v_a_1746_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0(lean_object* v_00_u03b2_1754_, lean_object* v_m_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_m_1755_, v_a_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___boxed(lean_object* v_00_u03b2_1758_, lean_object* v_m_1759_, lean_object* v_a_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0(v_00_u03b2_1758_, v_m_1759_, v_a_1760_);
lean_dec_ref(v_a_1760_);
lean_dec_ref(v_m_1759_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1(lean_object* v_00_u03b2_1762_, lean_object* v_m_1763_, lean_object* v_a_1764_, lean_object* v_b_1765_){
_start:
{
lean_object* v___x_1766_; 
v___x_1766_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(v_m_1763_, v_a_1764_, v_b_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2(lean_object* v_x_1767_, lean_object* v_x_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___redArg(v_x_1767_, v_x_1768_, v___y_1770_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2___boxed(lean_object* v_x_1777_, lean_object* v_x_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l_List_mapM_loop___at___00Lean_Meta_Closure_collectExprAux_spec__2(v_x_1777_, v_x_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7(lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_){
_start:
{
lean_object* v___x_1794_; 
v___x_1794_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___redArg(v___y_1792_);
return v___x_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7___boxed(lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Closure_collectExprAux_spec__3_spec__7(v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0(lean_object* v_00_u03b2_1803_, lean_object* v_a_1804_, lean_object* v_x_1805_){
_start:
{
lean_object* v___x_1806_; 
v___x_1806_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___redArg(v_a_1804_, v_x_1805_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1807_, lean_object* v_a_1808_, lean_object* v_x_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0_spec__0(v_00_u03b2_1807_, v_a_1808_, v_x_1809_);
lean_dec(v_x_1809_);
lean_dec_ref(v_a_1808_);
return v_res_1810_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2(lean_object* v_00_u03b2_1811_, lean_object* v_a_1812_, lean_object* v_x_1813_){
_start:
{
uint8_t v___x_1814_; 
v___x_1814_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___redArg(v_a_1812_, v_x_1813_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1815_, lean_object* v_a_1816_, lean_object* v_x_1817_){
_start:
{
uint8_t v_res_1818_; lean_object* v_r_1819_; 
v_res_1818_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__2(v_00_u03b2_1815_, v_a_1816_, v_x_1817_);
lean_dec(v_x_1817_);
lean_dec_ref(v_a_1816_);
v_r_1819_ = lean_box(v_res_1818_);
return v_r_1819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3(lean_object* v_00_u03b2_1820_, lean_object* v_data_1821_){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3___redArg(v_data_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4(lean_object* v_00_u03b2_1823_, lean_object* v_a_1824_, lean_object* v_b_1825_, lean_object* v_x_1826_){
_start:
{
lean_object* v___x_1827_; 
v___x_1827_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__4___redArg(v_a_1824_, v_b_1825_, v_x_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1828_, lean_object* v_i_1829_, lean_object* v_source_1830_, lean_object* v_target_1831_){
_start:
{
lean_object* v___x_1832_; 
v___x_1832_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6___redArg(v_i_1829_, v_source_1830_, v_target_1831_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_1833_, lean_object* v_x_1834_, lean_object* v_x_1835_){
_start:
{
lean_object* v___x_1836_; 
v___x_1836_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1_spec__3_spec__6_spec__10___redArg(v_x_1834_, v_x_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExpr(lean_object* v_e_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v___x_1845_; 
v___x_1845_ = l_Lean_Meta_Closure_preprocess(v_e_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_);
if (lean_ptr_tag(v___x_1845_) == 0)
{
lean_object* v_a_1846_; uint8_t v___x_1890_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
v___x_1890_ = l_Lean_Expr_hasLevelParam(v_a_1846_);
if (v___x_1890_ == 0)
{
uint8_t v___x_1891_; 
v___x_1891_ = l_Lean_Expr_hasFVar(v_a_1846_);
if (v___x_1891_ == 0)
{
uint8_t v___x_1892_; 
v___x_1892_ = l_Lean_Expr_hasMVar(v_a_1846_);
if (v___x_1892_ == 0)
{
return v___x_1845_;
}
else
{
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
goto v___jp_1847_;
}
}
else
{
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
goto v___jp_1847_;
}
}
else
{
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
goto v___jp_1847_;
}
v___jp_1847_:
{
lean_object* v___x_1848_; lean_object* v_visitedExpr_1849_; lean_object* v___x_1850_; 
v___x_1848_ = lean_st_ref_get(v_a_1839_);
v_visitedExpr_1849_ = lean_ctor_get(v___x_1848_, 1);
lean_inc_ref(v_visitedExpr_1849_);
lean_dec(v___x_1848_);
v___x_1850_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Closure_collectExprAux_spec__0___redArg(v_visitedExpr_1849_, v_a_1846_);
lean_dec_ref(v_visitedExpr_1849_);
if (!lean_is_scalar(v___x_1850_))
{
lean_object* v_val_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1889_; 
lean_dec(v_a_1846_);
v_val_1882_ = lean_ctor_get(v___x_1850_, 0);
v_isSharedCheck_1889_ = !lean_is_exclusive(v___x_1850_);
if (v_isSharedCheck_1889_ == 0)
{
v___x_1884_ = v___x_1850_;
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_val_1882_);
lean_dec(v___x_1850_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1887_; 
if (v_isShared_1885_ == 0)
{
lean_ctor_set_tag(v___x_1884_, 0);
v___x_1887_ = v___x_1884_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_val_1882_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
}
else
{
lean_object* v___x_1851_; 
lean_inc(v_a_1846_);
v___x_1851_ = l_Lean_Meta_Closure_collectExprAux(v_a_1846_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_);
if (lean_ptr_tag(v___x_1851_) == 0)
{
lean_object* v_a_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1881_; 
v_a_1852_ = lean_ctor_get(v___x_1851_, 0);
v_isSharedCheck_1881_ = !lean_is_exclusive(v___x_1851_);
if (v_isSharedCheck_1881_ == 0)
{
v___x_1854_ = v___x_1851_;
v_isShared_1855_ = v_isSharedCheck_1881_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_a_1852_);
lean_dec(v___x_1851_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1881_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1856_; lean_object* v_visitedLevel_1857_; lean_object* v_visitedExpr_1858_; lean_object* v_levelParams_1859_; lean_object* v_nextLevelIdx_1860_; lean_object* v_levelArgs_1861_; lean_object* v_newLocalDecls_1862_; lean_object* v_newLocalDeclsForMVars_1863_; lean_object* v_newLetDecls_1864_; lean_object* v_nextExprIdx_1865_; lean_object* v_exprMVarArgs_1866_; lean_object* v_exprFVarArgs_1867_; lean_object* v_toProcess_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1880_; 
v___x_1856_ = lean_st_ref_take(v_a_1839_);
v_visitedLevel_1857_ = lean_ctor_get(v___x_1856_, 0);
v_visitedExpr_1858_ = lean_ctor_get(v___x_1856_, 1);
v_levelParams_1859_ = lean_ctor_get(v___x_1856_, 2);
v_nextLevelIdx_1860_ = lean_ctor_get(v___x_1856_, 3);
v_levelArgs_1861_ = lean_ctor_get(v___x_1856_, 4);
v_newLocalDecls_1862_ = lean_ctor_get(v___x_1856_, 5);
v_newLocalDeclsForMVars_1863_ = lean_ctor_get(v___x_1856_, 6);
v_newLetDecls_1864_ = lean_ctor_get(v___x_1856_, 7);
v_nextExprIdx_1865_ = lean_ctor_get(v___x_1856_, 8);
v_exprMVarArgs_1866_ = lean_ctor_get(v___x_1856_, 9);
v_exprFVarArgs_1867_ = lean_ctor_get(v___x_1856_, 10);
v_toProcess_1868_ = lean_ctor_get(v___x_1856_, 11);
v_isSharedCheck_1880_ = !lean_is_exclusive(v___x_1856_);
if (v_isSharedCheck_1880_ == 0)
{
v___x_1870_ = v___x_1856_;
v_isShared_1871_ = v_isSharedCheck_1880_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_toProcess_1868_);
lean_inc(v_exprFVarArgs_1867_);
lean_inc(v_exprMVarArgs_1866_);
lean_inc(v_nextExprIdx_1865_);
lean_inc(v_newLetDecls_1864_);
lean_inc(v_newLocalDeclsForMVars_1863_);
lean_inc(v_newLocalDecls_1862_);
lean_inc(v_levelArgs_1861_);
lean_inc(v_nextLevelIdx_1860_);
lean_inc(v_levelParams_1859_);
lean_inc(v_visitedExpr_1858_);
lean_inc(v_visitedLevel_1857_);
lean_dec(v___x_1856_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1880_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1872_; lean_object* v___x_1874_; 
lean_inc(v_a_1852_);
v___x_1872_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Closure_collectExprAux_spec__1___redArg(v_visitedExpr_1858_, v_a_1846_, v_a_1852_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 1, v___x_1872_);
v___x_1874_ = v___x_1870_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_visitedLevel_1857_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v___x_1872_);
lean_ctor_set(v_reuseFailAlloc_1879_, 2, v_levelParams_1859_);
lean_ctor_set(v_reuseFailAlloc_1879_, 3, v_nextLevelIdx_1860_);
lean_ctor_set(v_reuseFailAlloc_1879_, 4, v_levelArgs_1861_);
lean_ctor_set(v_reuseFailAlloc_1879_, 5, v_newLocalDecls_1862_);
lean_ctor_set(v_reuseFailAlloc_1879_, 6, v_newLocalDeclsForMVars_1863_);
lean_ctor_set(v_reuseFailAlloc_1879_, 7, v_newLetDecls_1864_);
lean_ctor_set(v_reuseFailAlloc_1879_, 8, v_nextExprIdx_1865_);
lean_ctor_set(v_reuseFailAlloc_1879_, 9, v_exprMVarArgs_1866_);
lean_ctor_set(v_reuseFailAlloc_1879_, 10, v_exprFVarArgs_1867_);
lean_ctor_set(v_reuseFailAlloc_1879_, 11, v_toProcess_1868_);
v___x_1874_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
lean_object* v___x_1875_; lean_object* v___x_1877_; 
v___x_1875_ = lean_st_ref_put(v_a_1839_, v___x_1874_);
if (v_isShared_1855_ == 0)
{
v___x_1877_ = v___x_1854_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_a_1852_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
return v___x_1877_;
}
}
}
}
}
else
{
lean_dec(v_a_1846_);
return v___x_1851_;
}
}
}
}
else
{
return v___x_1845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_collectExpr___boxed(lean_object* v_e_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_){
_start:
{
lean_object* v_res_1901_; 
v_res_1901_ = l_Lean_Meta_Closure_collectExpr(v_e_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
lean_dec(v_a_1899_);
lean_dec_ref(v_a_1898_);
lean_dec(v_a_1897_);
lean_dec_ref(v_a_1896_);
lean_dec(v_a_1895_);
lean_dec_ref(v_a_1894_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux(lean_object* v_lctx_1902_, lean_object* v_i_1903_, lean_object* v_toProcess_1904_, lean_object* v_elem_1905_){
_start:
{
lean_object* v___x_1906_; uint8_t v___x_1907_; 
v___x_1906_ = lean_array_get_size(v_toProcess_1904_);
v___x_1907_ = lean_nat_dec_lt(v_i_1903_, v___x_1906_);
if (v___x_1907_ == 0)
{
lean_object* v___x_1908_; 
lean_dec(v_i_1903_);
v___x_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1908_, 0, v_elem_1905_);
lean_ctor_set(v___x_1908_, 1, v_toProcess_1904_);
return v___x_1908_;
}
else
{
lean_object* v_fvarId_1909_; lean_object* v_elem_x27_1910_; lean_object* v_fvarId_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; uint8_t v___x_1916_; 
v_fvarId_1909_ = lean_ctor_get(v_elem_1905_, 0);
v_elem_x27_1910_ = lean_array_fget_borrowed(v_toProcess_1904_, v_i_1903_);
v_fvarId_1911_ = lean_ctor_get(v_elem_x27_1910_, 0);
v___x_1912_ = l_Lean_LocalContext_get_x21(v_lctx_1902_, v_fvarId_1909_);
v___x_1913_ = l_Lean_LocalDecl_index(v___x_1912_);
lean_dec_ref(v___x_1912_);
v___x_1914_ = l_Lean_LocalContext_get_x21(v_lctx_1902_, v_fvarId_1911_);
v___x_1915_ = l_Lean_LocalDecl_index(v___x_1914_);
lean_dec_ref(v___x_1914_);
v___x_1916_ = lean_nat_dec_lt(v___x_1913_, v___x_1915_);
lean_dec(v___x_1915_);
lean_dec(v___x_1913_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1917_ = lean_unsigned_to_nat(1u);
v___x_1918_ = lean_nat_add(v_i_1903_, v___x_1917_);
lean_dec(v_i_1903_);
v_i_1903_ = v___x_1918_;
goto _start;
}
else
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; 
lean_inc(v_elem_x27_1910_);
v___x_1920_ = lean_unsigned_to_nat(1u);
v___x_1921_ = lean_nat_add(v_i_1903_, v___x_1920_);
v___x_1922_ = lean_array_fset(v_toProcess_1904_, v_i_1903_, v_elem_1905_);
lean_dec(v_i_1903_);
v_i_1903_ = v___x_1921_;
v_toProcess_1904_ = v___x_1922_;
v_elem_1905_ = v_elem_x27_1910_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcessAux___boxed(lean_object* v_lctx_1924_, lean_object* v_i_1925_, lean_object* v_toProcess_1926_, lean_object* v_elem_1927_){
_start:
{
lean_object* v_res_1928_; 
v_res_1928_ = l_Lean_Meta_Closure_pickNextToProcessAux(v_lctx_1924_, v_i_1925_, v_toProcess_1926_, v_elem_1927_);
lean_dec_ref(v_lctx_1924_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
lean_object* v_lctx_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v_toProcess_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; uint8_t v___x_1938_; 
v_lctx_1932_ = lean_ctor_get(v_a_1930_, 2);
v___x_1933_ = ((lean_object*)(l_Lean_Meta_Closure_instInhabitedToProcessElement_default));
v___x_1934_ = lean_st_ref_get(v_a_1929_);
v_toProcess_1935_ = lean_ctor_get(v___x_1934_, 11);
lean_inc_ref(v_toProcess_1935_);
lean_dec(v___x_1934_);
v___x_1936_ = lean_array_get_size(v_toProcess_1935_);
lean_dec_ref(v_toProcess_1935_);
v___x_1937_ = lean_unsigned_to_nat(0u);
v___x_1938_ = lean_nat_dec_eq(v___x_1936_, v___x_1937_);
if (v___x_1938_ == 0)
{
lean_object* v___x_1939_; lean_object* v_visitedLevel_1940_; lean_object* v_visitedExpr_1941_; lean_object* v_levelParams_1942_; lean_object* v_nextLevelIdx_1943_; lean_object* v_levelArgs_1944_; lean_object* v_newLocalDecls_1945_; lean_object* v_newLocalDeclsForMVars_1946_; lean_object* v_newLetDecls_1947_; lean_object* v_nextExprIdx_1948_; lean_object* v_exprMVarArgs_1949_; lean_object* v_exprFVarArgs_1950_; lean_object* v_toProcess_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1969_; 
v___x_1939_ = lean_st_ref_take(v_a_1929_);
v_visitedLevel_1940_ = lean_ctor_get(v___x_1939_, 0);
v_visitedExpr_1941_ = lean_ctor_get(v___x_1939_, 1);
v_levelParams_1942_ = lean_ctor_get(v___x_1939_, 2);
v_nextLevelIdx_1943_ = lean_ctor_get(v___x_1939_, 3);
v_levelArgs_1944_ = lean_ctor_get(v___x_1939_, 4);
v_newLocalDecls_1945_ = lean_ctor_get(v___x_1939_, 5);
v_newLocalDeclsForMVars_1946_ = lean_ctor_get(v___x_1939_, 6);
v_newLetDecls_1947_ = lean_ctor_get(v___x_1939_, 7);
v_nextExprIdx_1948_ = lean_ctor_get(v___x_1939_, 8);
v_exprMVarArgs_1949_ = lean_ctor_get(v___x_1939_, 9);
v_exprFVarArgs_1950_ = lean_ctor_get(v___x_1939_, 10);
v_toProcess_1951_ = lean_ctor_get(v___x_1939_, 11);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1939_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1953_ = v___x_1939_;
v_isShared_1954_ = v_isSharedCheck_1969_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_toProcess_1951_);
lean_inc(v_exprFVarArgs_1950_);
lean_inc(v_exprMVarArgs_1949_);
lean_inc(v_nextExprIdx_1948_);
lean_inc(v_newLetDecls_1947_);
lean_inc(v_newLocalDeclsForMVars_1946_);
lean_inc(v_newLocalDecls_1945_);
lean_inc(v_levelArgs_1944_);
lean_inc(v_nextLevelIdx_1943_);
lean_inc(v_levelParams_1942_);
lean_inc(v_visitedExpr_1941_);
lean_inc(v_visitedLevel_1940_);
lean_dec(v___x_1939_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1969_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v_fst_1961_; lean_object* v_snd_1962_; lean_object* v___x_1963_; lean_object* v___x_1965_; 
v___x_1955_ = lean_array_get_size(v_toProcess_1951_);
v___x_1956_ = lean_unsigned_to_nat(1u);
v___x_1957_ = lean_nat_sub(v___x_1955_, v___x_1956_);
v___x_1958_ = lean_array_get(v___x_1933_, v_toProcess_1951_, v___x_1957_);
lean_dec(v___x_1957_);
v___x_1959_ = lean_array_pop(v_toProcess_1951_);
v___x_1960_ = l_Lean_Meta_Closure_pickNextToProcessAux(v_lctx_1932_, v___x_1937_, v___x_1959_, v___x_1958_);
v_fst_1961_ = lean_ctor_get(v___x_1960_, 0);
lean_inc(v_fst_1961_);
v_snd_1962_ = lean_ctor_get(v___x_1960_, 1);
lean_inc(v_snd_1962_);
lean_dec_ref(v___x_1960_);
v___x_1963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1963_, 0, v_fst_1961_);
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 11, v_snd_1962_);
v___x_1965_ = v___x_1953_;
goto v_reusejp_1964_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_visitedLevel_1940_);
lean_ctor_set(v_reuseFailAlloc_1968_, 1, v_visitedExpr_1941_);
lean_ctor_set(v_reuseFailAlloc_1968_, 2, v_levelParams_1942_);
lean_ctor_set(v_reuseFailAlloc_1968_, 3, v_nextLevelIdx_1943_);
lean_ctor_set(v_reuseFailAlloc_1968_, 4, v_levelArgs_1944_);
lean_ctor_set(v_reuseFailAlloc_1968_, 5, v_newLocalDecls_1945_);
lean_ctor_set(v_reuseFailAlloc_1968_, 6, v_newLocalDeclsForMVars_1946_);
lean_ctor_set(v_reuseFailAlloc_1968_, 7, v_newLetDecls_1947_);
lean_ctor_set(v_reuseFailAlloc_1968_, 8, v_nextExprIdx_1948_);
lean_ctor_set(v_reuseFailAlloc_1968_, 9, v_exprMVarArgs_1949_);
lean_ctor_set(v_reuseFailAlloc_1968_, 10, v_exprFVarArgs_1950_);
lean_ctor_set(v_reuseFailAlloc_1968_, 11, v_snd_1962_);
v___x_1965_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1964_;
}
v_reusejp_1964_:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; 
v___x_1966_ = lean_st_ref_put(v_a_1929_, v___x_1965_);
v___x_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1963_);
return v___x_1967_;
}
}
}
else
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1970_ = lean_box(0);
v___x_1971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg___boxed(lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(v_a_1972_, v_a_1973_);
lean_dec_ref(v_a_1973_);
lean_dec(v_a_1972_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f(lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_){
_start:
{
lean_object* v___x_1983_; 
v___x_1983_ = l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(v_a_1977_, v_a_1978_);
return v___x_1983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pickNextToProcess_x3f___boxed(lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_){
_start:
{
lean_object* v_res_1991_; 
v_res_1991_ = l_Lean_Meta_Closure_pickNextToProcess_x3f(v_a_1984_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_);
lean_dec(v_a_1989_);
lean_dec_ref(v_a_1988_);
lean_dec(v_a_1987_);
lean_dec_ref(v_a_1986_);
lean_dec(v_a_1985_);
lean_dec_ref(v_a_1984_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___redArg(lean_object* v_e_1992_, lean_object* v_a_1993_){
_start:
{
lean_object* v___x_1995_; lean_object* v_visitedLevel_1996_; lean_object* v_visitedExpr_1997_; lean_object* v_levelParams_1998_; lean_object* v_nextLevelIdx_1999_; lean_object* v_levelArgs_2000_; lean_object* v_newLocalDecls_2001_; lean_object* v_newLocalDeclsForMVars_2002_; lean_object* v_newLetDecls_2003_; lean_object* v_nextExprIdx_2004_; lean_object* v_exprMVarArgs_2005_; lean_object* v_exprFVarArgs_2006_; lean_object* v_toProcess_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2018_; 
v___x_1995_ = lean_st_ref_take(v_a_1993_);
v_visitedLevel_1996_ = lean_ctor_get(v___x_1995_, 0);
v_visitedExpr_1997_ = lean_ctor_get(v___x_1995_, 1);
v_levelParams_1998_ = lean_ctor_get(v___x_1995_, 2);
v_nextLevelIdx_1999_ = lean_ctor_get(v___x_1995_, 3);
v_levelArgs_2000_ = lean_ctor_get(v___x_1995_, 4);
v_newLocalDecls_2001_ = lean_ctor_get(v___x_1995_, 5);
v_newLocalDeclsForMVars_2002_ = lean_ctor_get(v___x_1995_, 6);
v_newLetDecls_2003_ = lean_ctor_get(v___x_1995_, 7);
v_nextExprIdx_2004_ = lean_ctor_get(v___x_1995_, 8);
v_exprMVarArgs_2005_ = lean_ctor_get(v___x_1995_, 9);
v_exprFVarArgs_2006_ = lean_ctor_get(v___x_1995_, 10);
v_toProcess_2007_ = lean_ctor_get(v___x_1995_, 11);
v_isSharedCheck_2018_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2018_ == 0)
{
v___x_2009_ = v___x_1995_;
v_isShared_2010_ = v_isSharedCheck_2018_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_toProcess_2007_);
lean_inc(v_exprFVarArgs_2006_);
lean_inc(v_exprMVarArgs_2005_);
lean_inc(v_nextExprIdx_2004_);
lean_inc(v_newLetDecls_2003_);
lean_inc(v_newLocalDeclsForMVars_2002_);
lean_inc(v_newLocalDecls_2001_);
lean_inc(v_levelArgs_2000_);
lean_inc(v_nextLevelIdx_1999_);
lean_inc(v_levelParams_1998_);
lean_inc(v_visitedExpr_1997_);
lean_inc(v_visitedLevel_1996_);
lean_dec(v___x_1995_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2018_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2014_; 
v___x_2011_ = lean_box(0);
v___x_2012_ = lean_array_push(v_exprFVarArgs_2006_, v_e_1992_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 10, v___x_2012_);
v___x_2014_ = v___x_2009_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v_visitedLevel_1996_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v_visitedExpr_1997_);
lean_ctor_set(v_reuseFailAlloc_2017_, 2, v_levelParams_1998_);
lean_ctor_set(v_reuseFailAlloc_2017_, 3, v_nextLevelIdx_1999_);
lean_ctor_set(v_reuseFailAlloc_2017_, 4, v_levelArgs_2000_);
lean_ctor_set(v_reuseFailAlloc_2017_, 5, v_newLocalDecls_2001_);
lean_ctor_set(v_reuseFailAlloc_2017_, 6, v_newLocalDeclsForMVars_2002_);
lean_ctor_set(v_reuseFailAlloc_2017_, 7, v_newLetDecls_2003_);
lean_ctor_set(v_reuseFailAlloc_2017_, 8, v_nextExprIdx_2004_);
lean_ctor_set(v_reuseFailAlloc_2017_, 9, v_exprMVarArgs_2005_);
lean_ctor_set(v_reuseFailAlloc_2017_, 10, v___x_2012_);
lean_ctor_set(v_reuseFailAlloc_2017_, 11, v_toProcess_2007_);
v___x_2014_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; 
v___x_2015_ = lean_st_ref_put(v_a_1993_, v___x_2014_);
v___x_2016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2011_);
return v___x_2016_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___redArg___boxed(lean_object* v_e_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_){
_start:
{
lean_object* v_res_2022_; 
v_res_2022_ = l_Lean_Meta_Closure_pushFVarArg___redArg(v_e_2019_, v_a_2020_);
lean_dec(v_a_2020_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg(lean_object* v_e_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
lean_object* v___x_2031_; 
v___x_2031_ = l_Lean_Meta_Closure_pushFVarArg___redArg(v_e_2023_, v_a_2025_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushFVarArg___boxed(lean_object* v_e_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Lean_Meta_Closure_pushFVarArg(v_e_2032_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_);
lean_dec(v_a_2038_);
lean_dec_ref(v_a_2037_);
lean_dec(v_a_2036_);
lean_dec_ref(v_a_2035_);
lean_dec(v_a_2034_);
lean_dec_ref(v_a_2033_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushLocalDecl(lean_object* v_newFVarId_2041_, lean_object* v_userName_2042_, lean_object* v_type_2043_, uint8_t v_bi_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_){
_start:
{
lean_object* v___x_2052_; 
v___x_2052_ = l_Lean_Meta_Closure_collectExpr(v_type_2043_, v_a_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
if (lean_ptr_tag(v___x_2052_) == 0)
{
lean_object* v_a_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2086_; 
v_a_2053_ = lean_ctor_get(v___x_2052_, 0);
v_isSharedCheck_2086_ = !lean_is_exclusive(v___x_2052_);
if (v_isSharedCheck_2086_ == 0)
{
v___x_2055_ = v___x_2052_;
v_isShared_2056_ = v_isSharedCheck_2086_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_a_2053_);
lean_dec(v___x_2052_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2086_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2057_; lean_object* v_visitedLevel_2058_; lean_object* v_visitedExpr_2059_; lean_object* v_levelParams_2060_; lean_object* v_nextLevelIdx_2061_; lean_object* v_levelArgs_2062_; lean_object* v_newLocalDecls_2063_; lean_object* v_newLocalDeclsForMVars_2064_; lean_object* v_newLetDecls_2065_; lean_object* v_nextExprIdx_2066_; lean_object* v_exprMVarArgs_2067_; lean_object* v_exprFVarArgs_2068_; lean_object* v_toProcess_2069_; lean_object* v___x_2071_; uint8_t v_isShared_2072_; uint8_t v_isSharedCheck_2085_; 
v___x_2057_ = lean_st_ref_take(v_a_2046_);
v_visitedLevel_2058_ = lean_ctor_get(v___x_2057_, 0);
v_visitedExpr_2059_ = lean_ctor_get(v___x_2057_, 1);
v_levelParams_2060_ = lean_ctor_get(v___x_2057_, 2);
v_nextLevelIdx_2061_ = lean_ctor_get(v___x_2057_, 3);
v_levelArgs_2062_ = lean_ctor_get(v___x_2057_, 4);
v_newLocalDecls_2063_ = lean_ctor_get(v___x_2057_, 5);
v_newLocalDeclsForMVars_2064_ = lean_ctor_get(v___x_2057_, 6);
v_newLetDecls_2065_ = lean_ctor_get(v___x_2057_, 7);
v_nextExprIdx_2066_ = lean_ctor_get(v___x_2057_, 8);
v_exprMVarArgs_2067_ = lean_ctor_get(v___x_2057_, 9);
v_exprFVarArgs_2068_ = lean_ctor_get(v___x_2057_, 10);
v_toProcess_2069_ = lean_ctor_get(v___x_2057_, 11);
v_isSharedCheck_2085_ = !lean_is_exclusive(v___x_2057_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2071_ = v___x_2057_;
v_isShared_2072_ = v_isSharedCheck_2085_;
goto v_resetjp_2070_;
}
else
{
lean_inc(v_toProcess_2069_);
lean_inc(v_exprFVarArgs_2068_);
lean_inc(v_exprMVarArgs_2067_);
lean_inc(v_nextExprIdx_2066_);
lean_inc(v_newLetDecls_2065_);
lean_inc(v_newLocalDeclsForMVars_2064_);
lean_inc(v_newLocalDecls_2063_);
lean_inc(v_levelArgs_2062_);
lean_inc(v_nextLevelIdx_2061_);
lean_inc(v_levelParams_2060_);
lean_inc(v_visitedExpr_2059_);
lean_inc(v_visitedLevel_2058_);
lean_dec(v___x_2057_);
v___x_2071_ = lean_box(0);
v_isShared_2072_ = v_isSharedCheck_2085_;
goto v_resetjp_2070_;
}
v_resetjp_2070_:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2073_ = lean_box(0);
v___x_2074_ = lean_unsigned_to_nat(0u);
v___x_2075_ = 0;
v___x_2076_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2076_, 0, v___x_2074_);
lean_ctor_set(v___x_2076_, 1, v_newFVarId_2041_);
lean_ctor_set(v___x_2076_, 2, v_userName_2042_);
lean_ctor_set(v___x_2076_, 3, v_a_2053_);
lean_ctor_set_uint8(v___x_2076_, sizeof(void*)*4, v_bi_2044_);
lean_ctor_set_uint8(v___x_2076_, sizeof(void*)*4 + 1, v___x_2075_);
v___x_2077_ = lean_array_push(v_newLocalDecls_2063_, v___x_2076_);
if (v_isShared_2072_ == 0)
{
lean_ctor_set(v___x_2071_, 5, v___x_2077_);
v___x_2079_ = v___x_2071_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_visitedLevel_2058_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v_visitedExpr_2059_);
lean_ctor_set(v_reuseFailAlloc_2084_, 2, v_levelParams_2060_);
lean_ctor_set(v_reuseFailAlloc_2084_, 3, v_nextLevelIdx_2061_);
lean_ctor_set(v_reuseFailAlloc_2084_, 4, v_levelArgs_2062_);
lean_ctor_set(v_reuseFailAlloc_2084_, 5, v___x_2077_);
lean_ctor_set(v_reuseFailAlloc_2084_, 6, v_newLocalDeclsForMVars_2064_);
lean_ctor_set(v_reuseFailAlloc_2084_, 7, v_newLetDecls_2065_);
lean_ctor_set(v_reuseFailAlloc_2084_, 8, v_nextExprIdx_2066_);
lean_ctor_set(v_reuseFailAlloc_2084_, 9, v_exprMVarArgs_2067_);
lean_ctor_set(v_reuseFailAlloc_2084_, 10, v_exprFVarArgs_2068_);
lean_ctor_set(v_reuseFailAlloc_2084_, 11, v_toProcess_2069_);
v___x_2079_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
lean_object* v___x_2080_; lean_object* v___x_2082_; 
v___x_2080_ = lean_st_ref_put(v_a_2046_, v___x_2079_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 0, v___x_2073_);
v___x_2082_ = v___x_2055_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v___x_2073_);
v___x_2082_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
return v___x_2082_;
}
}
}
}
}
else
{
lean_object* v_a_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2094_; 
lean_dec(v_userName_2042_);
lean_dec(v_newFVarId_2041_);
v_a_2087_ = lean_ctor_get(v___x_2052_, 0);
v_isSharedCheck_2094_ = !lean_is_exclusive(v___x_2052_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2089_ = v___x_2052_;
v_isShared_2090_ = v_isSharedCheck_2094_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_a_2087_);
lean_dec(v___x_2052_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2094_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v___x_2092_; 
if (v_isShared_2090_ == 0)
{
v___x_2092_ = v___x_2089_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_a_2087_);
v___x_2092_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
return v___x_2092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_pushLocalDecl___boxed(lean_object* v_newFVarId_2095_, lean_object* v_userName_2096_, lean_object* v_type_2097_, lean_object* v_bi_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_){
_start:
{
uint8_t v_bi_boxed_2106_; lean_object* v_res_2107_; 
v_bi_boxed_2106_ = lean_unbox(v_bi_2098_);
v_res_2107_ = l_Lean_Meta_Closure_pushLocalDecl(v_newFVarId_2095_, v_userName_2096_, v_type_2097_, v_bi_boxed_2106_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_, v_a_2104_);
lean_dec(v_a_2104_);
lean_dec_ref(v_a_2103_);
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec(v_a_2100_);
lean_dec_ref(v_a_2099_);
return v_res_2107_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(lean_object* v_k_2108_, lean_object* v_t_2109_){
_start:
{
if (!lean_is_scalar(v_t_2109_))
{
lean_object* v_k_2110_; lean_object* v_l_2111_; lean_object* v_r_2112_; uint8_t v___x_2113_; 
v_k_2110_ = lean_ctor_get(v_t_2109_, 1);
v_l_2111_ = lean_ctor_get(v_t_2109_, 3);
v_r_2112_ = lean_ctor_get(v_t_2109_, 4);
v___x_2113_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2108_, v_k_2110_);
switch(v___x_2113_)
{
case 0:
{
v_t_2109_ = v_l_2111_;
goto _start;
}
case 1:
{
uint8_t v___x_2115_; 
v___x_2115_ = 1;
return v___x_2115_;
}
case 2:
{
v_t_2109_ = v_r_2112_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2117_; 
v___x_2117_ = 0;
return v___x_2117_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg___boxed(lean_object* v_k_2118_, lean_object* v_t_2119_){
_start:
{
uint8_t v_res_2120_; lean_object* v_r_2121_; 
v_res_2120_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(v_k_2118_, v_t_2119_);
lean_dec(v_t_2119_);
lean_dec(v_k_2118_);
v_r_2121_ = lean_box(v_res_2120_);
return v_r_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(lean_object* v_newFVarId_2122_, lean_object* v_a_2123_, size_t v_sz_2124_, size_t v_i_2125_, lean_object* v_bs_2126_){
_start:
{
uint8_t v___x_2127_; 
v___x_2127_ = lean_usize_dec_lt(v_i_2125_, v_sz_2124_);
if (v___x_2127_ == 0)
{
lean_dec(v_newFVarId_2122_);
return v_bs_2126_;
}
else
{
lean_object* v_v_2128_; lean_object* v___x_2129_; lean_object* v_bs_x27_2130_; lean_object* v___x_2131_; size_t v___x_2132_; size_t v___x_2133_; lean_object* v___x_2134_; 
v_v_2128_ = lean_array_uget(v_bs_2126_, v_i_2125_);
v___x_2129_ = lean_unsigned_to_nat(0u);
v_bs_x27_2130_ = lean_array_uset(v_bs_2126_, v_i_2125_, v___x_2129_);
lean_inc(v_newFVarId_2122_);
v___x_2131_ = l_Lean_LocalDecl_replaceFVarId(v_newFVarId_2122_, v_a_2123_, v_v_2128_);
v___x_2132_ = ((size_t)1ULL);
v___x_2133_ = lean_usize_add(v_i_2125_, v___x_2132_);
v___x_2134_ = lean_array_uset(v_bs_x27_2130_, v_i_2125_, v___x_2131_);
v_i_2125_ = v___x_2133_;
v_bs_2126_ = v___x_2134_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1___boxed(lean_object* v_newFVarId_2136_, lean_object* v_a_2137_, lean_object* v_sz_2138_, lean_object* v_i_2139_, lean_object* v_bs_2140_){
_start:
{
size_t v_sz_boxed_2141_; size_t v_i_boxed_2142_; lean_object* v_res_2143_; 
v_sz_boxed_2141_ = lean_unbox_usize(v_sz_2138_);
lean_dec(v_sz_2138_);
v_i_boxed_2142_ = lean_unbox_usize(v_i_2139_);
lean_dec(v_i_2139_);
v_res_2143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(v_newFVarId_2136_, v_a_2137_, v_sz_boxed_2141_, v_i_boxed_2142_, v_bs_2140_);
lean_dec_ref(v_a_2137_);
return v_res_2143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_process(lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = l_Lean_Meta_Closure_pickNextToProcess_x3f___redArg(v_a_2145_, v_a_2146_);
if (lean_ptr_tag(v___x_2151_) == 0)
{
lean_object* v_a_2152_; lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2279_; 
v_a_2152_ = lean_ctor_get(v___x_2151_, 0);
v_isSharedCheck_2279_ = !lean_is_exclusive(v___x_2151_);
if (v_isSharedCheck_2279_ == 0)
{
v___x_2154_ = v___x_2151_;
v_isShared_2155_ = v_isSharedCheck_2279_;
goto v_resetjp_2153_;
}
else
{
lean_inc(v_a_2152_);
lean_dec(v___x_2151_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2279_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
if (!lean_is_scalar(v_a_2152_))
{
lean_object* v_val_2160_; lean_object* v_fvarId_2161_; lean_object* v_newFVarId_2162_; lean_object* v___x_2163_; 
lean_del_object(v___x_2154_);
v_val_2160_ = lean_ctor_get(v_a_2152_, 0);
lean_inc(v_val_2160_);
lean_dec_ref_known(v_a_2152_, 1);
v_fvarId_2161_ = lean_ctor_get(v_val_2160_, 0);
lean_inc_n(v_fvarId_2161_, 2);
v_newFVarId_2162_ = lean_ctor_get(v_val_2160_, 1);
lean_inc(v_newFVarId_2162_);
lean_dec(v_val_2160_);
v___x_2163_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_2161_, v_a_2146_, v_a_2148_, v_a_2149_);
if (lean_ptr_tag(v___x_2163_) == 0)
{
lean_object* v_a_2164_; 
v_a_2164_ = lean_ctor_get(v___x_2163_, 0);
lean_inc(v_a_2164_);
lean_dec_ref_known(v___x_2163_, 1);
if (lean_obj_tag(v_a_2164_) == 0)
{
lean_object* v_userName_2165_; lean_object* v_type_2166_; uint8_t v_bi_2167_; lean_object* v___x_2168_; 
v_userName_2165_ = lean_ctor_get(v_a_2164_, 2);
lean_inc(v_userName_2165_);
v_type_2166_ = lean_ctor_get(v_a_2164_, 3);
lean_inc_ref(v_type_2166_);
v_bi_2167_ = lean_ctor_get_uint8(v_a_2164_, sizeof(void*)*4);
lean_dec_ref_known(v_a_2164_, 4);
v___x_2168_ = l_Lean_Meta_Closure_pushLocalDecl(v_newFVarId_2162_, v_userName_2165_, v_type_2166_, v_bi_2167_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
if (lean_ptr_tag(v___x_2168_) == 0)
{
lean_object* v___x_2169_; lean_object* v___x_2170_; 
lean_dec_ref_known(v___x_2168_, 1);
v___x_2169_ = l_Lean_mkFVar(v_fvarId_2161_);
v___x_2170_ = l_Lean_Meta_Closure_pushFVarArg___redArg(v___x_2169_, v_a_2145_);
if (lean_ptr_tag(v___x_2170_) == 0)
{
lean_dec_ref_known(v___x_2170_, 1);
goto _start;
}
else
{
return v___x_2170_;
}
}
else
{
lean_dec(v_fvarId_2161_);
return v___x_2168_;
}
}
else
{
lean_object* v_userName_2172_; lean_object* v_type_2173_; lean_object* v_value_2174_; uint8_t v_nondep_2175_; lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2268_; 
v_userName_2172_ = lean_ctor_get(v_a_2164_, 2);
v_type_2173_ = lean_ctor_get(v_a_2164_, 3);
v_value_2174_ = lean_ctor_get(v_a_2164_, 4);
v_nondep_2175_ = lean_ctor_get_uint8(v_a_2164_, sizeof(void*)*5);
v_isSharedCheck_2268_ = !lean_is_exclusive(v_a_2164_);
if (v_isSharedCheck_2268_ == 0)
{
lean_object* v_unused_2269_; lean_object* v_unused_2270_; 
v_unused_2269_ = lean_ctor_get(v_a_2164_, 1);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_a_2164_, 0);
lean_dec(v_unused_2270_);
v___x_2177_ = v_a_2164_;
v_isShared_2178_ = v_isSharedCheck_2268_;
goto v_resetjp_2176_;
}
else
{
lean_inc(v_value_2174_);
lean_inc(v_type_2173_);
lean_inc(v_userName_2172_);
lean_dec(v_a_2164_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2268_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2179_; 
v___x_2179_ = l_Lean_Meta_getZetaDeltaFVarIds___redArg(v_a_2147_);
if (lean_ptr_tag(v___x_2179_) == 0)
{
lean_object* v_a_2180_; 
v_a_2180_ = lean_ctor_get(v___x_2179_, 0);
lean_inc(v_a_2180_);
lean_dec_ref_known(v___x_2179_, 1);
if (v_nondep_2175_ == 0)
{
uint8_t v___x_2187_; 
v___x_2187_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(v_fvarId_2161_, v_a_2180_);
lean_dec(v_a_2180_);
if (v___x_2187_ == 0)
{
lean_del_object(v___x_2177_);
lean_dec_ref(v_value_2174_);
goto v___jp_2181_;
}
else
{
lean_object* v___x_2188_; 
lean_dec(v_fvarId_2161_);
v___x_2188_ = l_Lean_Meta_Closure_collectExpr(v_type_2173_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
if (lean_ptr_tag(v___x_2188_) == 0)
{
lean_object* v_a_2189_; lean_object* v___x_2190_; 
v_a_2189_ = lean_ctor_get(v___x_2188_, 0);
lean_inc(v_a_2189_);
lean_dec_ref_known(v___x_2188_, 1);
v___x_2190_ = l_Lean_Meta_Closure_collectExpr(v_value_2174_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
if (lean_ptr_tag(v___x_2190_) == 0)
{
lean_object* v_a_2191_; lean_object* v___x_2192_; lean_object* v_visitedLevel_2193_; lean_object* v_visitedExpr_2194_; lean_object* v_levelParams_2195_; lean_object* v_nextLevelIdx_2196_; lean_object* v_levelArgs_2197_; lean_object* v_newLocalDecls_2198_; lean_object* v_newLocalDeclsForMVars_2199_; lean_object* v_newLetDecls_2200_; lean_object* v_nextExprIdx_2201_; lean_object* v_exprMVarArgs_2202_; lean_object* v_exprFVarArgs_2203_; lean_object* v_toProcess_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2243_; 
v_a_2191_ = lean_ctor_get(v___x_2190_, 0);
lean_inc(v_a_2191_);
lean_dec_ref_known(v___x_2190_, 1);
v___x_2192_ = lean_st_ref_take(v_a_2145_);
v_visitedLevel_2193_ = lean_ctor_get(v___x_2192_, 0);
v_visitedExpr_2194_ = lean_ctor_get(v___x_2192_, 1);
v_levelParams_2195_ = lean_ctor_get(v___x_2192_, 2);
v_nextLevelIdx_2196_ = lean_ctor_get(v___x_2192_, 3);
v_levelArgs_2197_ = lean_ctor_get(v___x_2192_, 4);
v_newLocalDecls_2198_ = lean_ctor_get(v___x_2192_, 5);
v_newLocalDeclsForMVars_2199_ = lean_ctor_get(v___x_2192_, 6);
v_newLetDecls_2200_ = lean_ctor_get(v___x_2192_, 7);
v_nextExprIdx_2201_ = lean_ctor_get(v___x_2192_, 8);
v_exprMVarArgs_2202_ = lean_ctor_get(v___x_2192_, 9);
v_exprFVarArgs_2203_ = lean_ctor_get(v___x_2192_, 10);
v_toProcess_2204_ = lean_ctor_get(v___x_2192_, 11);
v_isSharedCheck_2243_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2243_ == 0)
{
v___x_2206_ = v___x_2192_;
v_isShared_2207_ = v_isSharedCheck_2243_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_toProcess_2204_);
lean_inc(v_exprFVarArgs_2203_);
lean_inc(v_exprMVarArgs_2202_);
lean_inc(v_nextExprIdx_2201_);
lean_inc(v_newLetDecls_2200_);
lean_inc(v_newLocalDeclsForMVars_2199_);
lean_inc(v_newLocalDecls_2198_);
lean_inc(v_levelArgs_2197_);
lean_inc(v_nextLevelIdx_2196_);
lean_inc(v_levelParams_2195_);
lean_inc(v_visitedExpr_2194_);
lean_inc(v_visitedLevel_2193_);
lean_dec(v___x_2192_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2243_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v___x_2208_; uint8_t v___x_2209_; lean_object* v___x_2211_; 
v___x_2208_ = lean_unsigned_to_nat(0u);
v___x_2209_ = 0;
lean_inc(v_a_2191_);
lean_inc(v_newFVarId_2162_);
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 4, v_a_2191_);
lean_ctor_set(v___x_2177_, 3, v_a_2189_);
lean_ctor_set(v___x_2177_, 1, v_newFVarId_2162_);
lean_ctor_set(v___x_2177_, 0, v___x_2208_);
v___x_2211_ = v___x_2177_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v___x_2208_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v_newFVarId_2162_);
lean_ctor_set(v_reuseFailAlloc_2242_, 2, v_userName_2172_);
lean_ctor_set(v_reuseFailAlloc_2242_, 3, v_a_2189_);
lean_ctor_set(v_reuseFailAlloc_2242_, 4, v_a_2191_);
lean_ctor_set_uint8(v_reuseFailAlloc_2242_, sizeof(void*)*5, v_nondep_2175_);
v___x_2211_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
lean_object* v___x_2212_; lean_object* v___x_2214_; 
lean_ctor_set_uint8(v___x_2211_, sizeof(void*)*5 + 1, v___x_2209_);
v___x_2212_ = lean_array_push(v_newLetDecls_2200_, v___x_2211_);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 7, v___x_2212_);
v___x_2214_ = v___x_2206_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_visitedLevel_2193_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v_visitedExpr_2194_);
lean_ctor_set(v_reuseFailAlloc_2241_, 2, v_levelParams_2195_);
lean_ctor_set(v_reuseFailAlloc_2241_, 3, v_nextLevelIdx_2196_);
lean_ctor_set(v_reuseFailAlloc_2241_, 4, v_levelArgs_2197_);
lean_ctor_set(v_reuseFailAlloc_2241_, 5, v_newLocalDecls_2198_);
lean_ctor_set(v_reuseFailAlloc_2241_, 6, v_newLocalDeclsForMVars_2199_);
lean_ctor_set(v_reuseFailAlloc_2241_, 7, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2241_, 8, v_nextExprIdx_2201_);
lean_ctor_set(v_reuseFailAlloc_2241_, 9, v_exprMVarArgs_2202_);
lean_ctor_set(v_reuseFailAlloc_2241_, 10, v_exprFVarArgs_2203_);
lean_ctor_set(v_reuseFailAlloc_2241_, 11, v_toProcess_2204_);
v___x_2214_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v_visitedLevel_2217_; lean_object* v_visitedExpr_2218_; lean_object* v_levelParams_2219_; lean_object* v_nextLevelIdx_2220_; lean_object* v_levelArgs_2221_; lean_object* v_newLocalDecls_2222_; lean_object* v_newLocalDeclsForMVars_2223_; lean_object* v_newLetDecls_2224_; lean_object* v_nextExprIdx_2225_; lean_object* v_exprMVarArgs_2226_; lean_object* v_exprFVarArgs_2227_; lean_object* v_toProcess_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2240_; 
v___x_2215_ = lean_st_ref_put(v_a_2145_, v___x_2214_);
v___x_2216_ = lean_st_ref_take(v_a_2145_);
v_visitedLevel_2217_ = lean_ctor_get(v___x_2216_, 0);
v_visitedExpr_2218_ = lean_ctor_get(v___x_2216_, 1);
v_levelParams_2219_ = lean_ctor_get(v___x_2216_, 2);
v_nextLevelIdx_2220_ = lean_ctor_get(v___x_2216_, 3);
v_levelArgs_2221_ = lean_ctor_get(v___x_2216_, 4);
v_newLocalDecls_2222_ = lean_ctor_get(v___x_2216_, 5);
v_newLocalDeclsForMVars_2223_ = lean_ctor_get(v___x_2216_, 6);
v_newLetDecls_2224_ = lean_ctor_get(v___x_2216_, 7);
v_nextExprIdx_2225_ = lean_ctor_get(v___x_2216_, 8);
v_exprMVarArgs_2226_ = lean_ctor_get(v___x_2216_, 9);
v_exprFVarArgs_2227_ = lean_ctor_get(v___x_2216_, 10);
v_toProcess_2228_ = lean_ctor_get(v___x_2216_, 11);
v_isSharedCheck_2240_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2240_ == 0)
{
v___x_2230_ = v___x_2216_;
v_isShared_2231_ = v_isSharedCheck_2240_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_toProcess_2228_);
lean_inc(v_exprFVarArgs_2227_);
lean_inc(v_exprMVarArgs_2226_);
lean_inc(v_nextExprIdx_2225_);
lean_inc(v_newLetDecls_2224_);
lean_inc(v_newLocalDeclsForMVars_2223_);
lean_inc(v_newLocalDecls_2222_);
lean_inc(v_levelArgs_2221_);
lean_inc(v_nextLevelIdx_2220_);
lean_inc(v_levelParams_2219_);
lean_inc(v_visitedExpr_2218_);
lean_inc(v_visitedLevel_2217_);
lean_dec(v___x_2216_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2240_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
size_t v_sz_2232_; size_t v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2236_; 
v_sz_2232_ = lean_array_size(v_newLocalDecls_2222_);
v___x_2233_ = ((size_t)0ULL);
v___x_2234_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_process_spec__1(v_newFVarId_2162_, v_a_2191_, v_sz_2232_, v___x_2233_, v_newLocalDecls_2222_);
lean_dec(v_a_2191_);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 5, v___x_2234_);
v___x_2236_ = v___x_2230_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2239_; 
v_reuseFailAlloc_2239_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_2239_, 0, v_visitedLevel_2217_);
lean_ctor_set(v_reuseFailAlloc_2239_, 1, v_visitedExpr_2218_);
lean_ctor_set(v_reuseFailAlloc_2239_, 2, v_levelParams_2219_);
lean_ctor_set(v_reuseFailAlloc_2239_, 3, v_nextLevelIdx_2220_);
lean_ctor_set(v_reuseFailAlloc_2239_, 4, v_levelArgs_2221_);
lean_ctor_set(v_reuseFailAlloc_2239_, 5, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2239_, 6, v_newLocalDeclsForMVars_2223_);
lean_ctor_set(v_reuseFailAlloc_2239_, 7, v_newLetDecls_2224_);
lean_ctor_set(v_reuseFailAlloc_2239_, 8, v_nextExprIdx_2225_);
lean_ctor_set(v_reuseFailAlloc_2239_, 9, v_exprMVarArgs_2226_);
lean_ctor_set(v_reuseFailAlloc_2239_, 10, v_exprFVarArgs_2227_);
lean_ctor_set(v_reuseFailAlloc_2239_, 11, v_toProcess_2228_);
v___x_2236_ = v_reuseFailAlloc_2239_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_st_ref_put(v_a_2145_, v___x_2236_);
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2251_; 
lean_dec(v_a_2189_);
lean_del_object(v___x_2177_);
lean_dec(v_userName_2172_);
lean_dec(v_newFVarId_2162_);
v_a_2244_ = lean_ctor_get(v___x_2190_, 0);
v_isSharedCheck_2251_ = !lean_is_exclusive(v___x_2190_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2246_ = v___x_2190_;
v_isShared_2247_ = v_isSharedCheck_2251_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_a_2244_);
lean_dec(v___x_2190_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2251_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2249_; 
if (v_isShared_2247_ == 0)
{
v___x_2249_ = v___x_2246_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_a_2244_);
v___x_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
return v___x_2249_;
}
}
}
}
else
{
lean_object* v_a_2252_; lean_object* v___x_2254_; uint8_t v_isShared_2255_; uint8_t v_isSharedCheck_2259_; 
lean_del_object(v___x_2177_);
lean_dec_ref(v_value_2174_);
lean_dec(v_userName_2172_);
lean_dec(v_newFVarId_2162_);
v_a_2252_ = lean_ctor_get(v___x_2188_, 0);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2188_);
if (v_isSharedCheck_2259_ == 0)
{
v___x_2254_ = v___x_2188_;
v_isShared_2255_ = v_isSharedCheck_2259_;
goto v_resetjp_2253_;
}
else
{
lean_inc(v_a_2252_);
lean_dec(v___x_2188_);
v___x_2254_ = lean_box(0);
v_isShared_2255_ = v_isSharedCheck_2259_;
goto v_resetjp_2253_;
}
v_resetjp_2253_:
{
lean_object* v___x_2257_; 
if (v_isShared_2255_ == 0)
{
v___x_2257_ = v___x_2254_;
goto v_reusejp_2256_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v_a_2252_);
v___x_2257_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2256_;
}
v_reusejp_2256_:
{
return v___x_2257_;
}
}
}
}
}
else
{
lean_dec(v_a_2180_);
lean_del_object(v___x_2177_);
lean_dec_ref(v_value_2174_);
goto v___jp_2181_;
}
v___jp_2181_:
{
uint8_t v___x_2182_; lean_object* v___x_2183_; 
v___x_2182_ = 0;
v___x_2183_ = l_Lean_Meta_Closure_pushLocalDecl(v_newFVarId_2162_, v_userName_2172_, v_type_2173_, v___x_2182_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
if (lean_ptr_tag(v___x_2183_) == 0)
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
lean_dec_ref_known(v___x_2183_, 1);
v___x_2184_ = l_Lean_mkFVar(v_fvarId_2161_);
v___x_2185_ = l_Lean_Meta_Closure_pushFVarArg___redArg(v___x_2184_, v_a_2145_);
if (lean_ptr_tag(v___x_2185_) == 0)
{
lean_dec_ref_known(v___x_2185_, 1);
goto _start;
}
else
{
return v___x_2185_;
}
}
else
{
lean_dec(v_fvarId_2161_);
return v___x_2183_;
}
}
}
else
{
lean_object* v_a_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2267_; 
lean_del_object(v___x_2177_);
lean_dec_ref(v_value_2174_);
lean_dec_ref(v_type_2173_);
lean_dec(v_userName_2172_);
lean_dec(v_newFVarId_2162_);
lean_dec(v_fvarId_2161_);
v_a_2260_ = lean_ctor_get(v___x_2179_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v___x_2179_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2262_ = v___x_2179_;
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_a_2260_);
lean_dec(v___x_2179_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v___x_2265_; 
if (v_isShared_2263_ == 0)
{
v___x_2265_ = v___x_2262_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v_a_2260_);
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
else
{
lean_object* v_a_2271_; lean_object* v___x_2273_; uint8_t v_isShared_2274_; uint8_t v_isSharedCheck_2278_; 
lean_dec(v_newFVarId_2162_);
lean_dec(v_fvarId_2161_);
v_a_2271_ = lean_ctor_get(v___x_2163_, 0);
v_isSharedCheck_2278_ = !lean_is_exclusive(v___x_2163_);
if (v_isSharedCheck_2278_ == 0)
{
v___x_2273_ = v___x_2163_;
v_isShared_2274_ = v_isSharedCheck_2278_;
goto v_resetjp_2272_;
}
else
{
lean_inc(v_a_2271_);
lean_dec(v___x_2163_);
v___x_2273_ = lean_box(0);
v_isShared_2274_ = v_isSharedCheck_2278_;
goto v_resetjp_2272_;
}
v_resetjp_2272_:
{
lean_object* v___x_2276_; 
if (v_isShared_2274_ == 0)
{
v___x_2276_ = v___x_2273_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2277_; 
v_reuseFailAlloc_2277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2277_, 0, v_a_2271_);
v___x_2276_ = v_reuseFailAlloc_2277_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
return v___x_2276_;
}
}
}
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2158_; 
v___x_2156_ = lean_box(0);
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 0, v___x_2156_);
v___x_2158_ = v___x_2154_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
else
{
lean_object* v_a_2280_; lean_object* v___x_2282_; uint8_t v_isShared_2283_; uint8_t v_isSharedCheck_2287_; 
v_a_2280_ = lean_ctor_get(v___x_2151_, 0);
v_isSharedCheck_2287_ = !lean_is_exclusive(v___x_2151_);
if (v_isSharedCheck_2287_ == 0)
{
v___x_2282_ = v___x_2151_;
v_isShared_2283_ = v_isSharedCheck_2287_;
goto v_resetjp_2281_;
}
else
{
lean_inc(v_a_2280_);
lean_dec(v___x_2151_);
v___x_2282_ = lean_box(0);
v_isShared_2283_ = v_isSharedCheck_2287_;
goto v_resetjp_2281_;
}
v_resetjp_2281_:
{
lean_object* v___x_2285_; 
if (v_isShared_2283_ == 0)
{
v___x_2285_ = v___x_2282_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v_a_2280_);
v___x_2285_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
return v___x_2285_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_process___boxed(lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
v_res_2295_ = l_Lean_Meta_Closure_process(v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_);
lean_dec(v_a_2293_);
lean_dec_ref(v_a_2292_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
return v_res_2295_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0(lean_object* v_00_u03b2_2296_, lean_object* v_k_2297_, lean_object* v_t_2298_){
_start:
{
uint8_t v___x_2299_; 
v___x_2299_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___redArg(v_k_2297_, v_t_2298_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0___boxed(lean_object* v_00_u03b2_2300_, lean_object* v_k_2301_, lean_object* v_t_2302_){
_start:
{
uint8_t v_res_2303_; lean_object* v_r_2304_; 
v_res_2303_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Closure_process_spec__0(v_00_u03b2_2300_, v_k_2301_, v_t_2302_);
lean_dec(v_t_2302_);
lean_dec(v_k_2301_);
v_r_2304_ = lean_box(v_res_2303_);
return v_r_2304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___lam__0(lean_object* v_decls_2305_, lean_object* v_xs_2306_, uint8_t v_isLambda_2307_, lean_object* v_i_2308_, lean_object* v_x_2309_, lean_object* v_b_2310_){
_start:
{
lean_object* v_decl_2311_; 
v_decl_2311_ = lean_array_fget_borrowed(v_decls_2305_, v_i_2308_);
if (lean_obj_tag(v_decl_2311_) == 0)
{
lean_object* v_userName_2312_; lean_object* v_type_2313_; uint8_t v_bi_2314_; lean_object* v_ty_2315_; 
v_userName_2312_ = lean_ctor_get(v_decl_2311_, 2);
v_type_2313_ = lean_ctor_get(v_decl_2311_, 3);
v_bi_2314_ = lean_ctor_get_uint8(v_decl_2311_, sizeof(void*)*4);
v_ty_2315_ = lean_expr_abstract_range(v_type_2313_, v_i_2308_, v_xs_2306_);
if (v_isLambda_2307_ == 0)
{
lean_object* v___x_2316_; 
lean_inc(v_userName_2312_);
v___x_2316_ = l_Lean_mkForall(v_userName_2312_, v_bi_2314_, v_ty_2315_, v_b_2310_);
return v___x_2316_;
}
else
{
lean_object* v___x_2317_; 
lean_inc(v_userName_2312_);
v___x_2317_ = l_Lean_mkLambda(v_userName_2312_, v_bi_2314_, v_ty_2315_, v_b_2310_);
return v___x_2317_;
}
}
else
{
lean_object* v_userName_2318_; lean_object* v_type_2319_; lean_object* v_value_2320_; uint8_t v_nondep_2321_; lean_object* v___x_2322_; uint8_t v___x_2323_; 
v_userName_2318_ = lean_ctor_get(v_decl_2311_, 2);
v_type_2319_ = lean_ctor_get(v_decl_2311_, 3);
v_value_2320_ = lean_ctor_get(v_decl_2311_, 4);
v_nondep_2321_ = lean_ctor_get_uint8(v_decl_2311_, sizeof(void*)*5);
v___x_2322_ = lean_unsigned_to_nat(0u);
v___x_2323_ = lean_expr_has_loose_bvar(v_b_2310_, v___x_2322_);
if (v___x_2323_ == 0)
{
lean_object* v___x_2324_; lean_object* v___x_2325_; 
v___x_2324_ = lean_unsigned_to_nat(1u);
v___x_2325_ = lean_expr_lower_loose_bvars(v_b_2310_, v___x_2324_, v___x_2324_);
lean_dec_ref(v_b_2310_);
return v___x_2325_;
}
else
{
lean_object* v_ty_2326_; lean_object* v_val_2327_; lean_object* v___x_2328_; 
v_ty_2326_ = lean_expr_abstract_range(v_type_2319_, v_i_2308_, v_xs_2306_);
v_val_2327_ = lean_expr_abstract_range(v_value_2320_, v_i_2308_, v_xs_2306_);
lean_inc(v_userName_2318_);
v___x_2328_ = l_Lean_Expr_letE___override(v_userName_2318_, v_ty_2326_, v_val_2327_, v_b_2310_, v_nondep_2321_);
return v___x_2328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___lam__0___boxed(lean_object* v_decls_2329_, lean_object* v_xs_2330_, lean_object* v_isLambda_2331_, lean_object* v_i_2332_, lean_object* v_x_2333_, lean_object* v_b_2334_){
_start:
{
uint8_t v_isLambda_boxed_2335_; lean_object* v_res_2336_; 
v_isLambda_boxed_2335_ = lean_unbox(v_isLambda_2331_);
v_res_2336_ = l_Lean_Meta_Closure_mkBinding___lam__0(v_decls_2329_, v_xs_2330_, v_isLambda_boxed_2335_, v_i_2332_, v_x_2333_, v_b_2334_);
lean_dec(v_i_2332_);
lean_dec_ref(v_xs_2330_);
lean_dec_ref(v_decls_2329_);
return v_res_2336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding(uint8_t v_isLambda_2357_, lean_object* v_decls_2358_, lean_object* v_b_2359_){
_start:
{
lean_object* v___f_2360_; lean_object* v___x_2361_; size_t v_sz_2362_; size_t v___x_2363_; lean_object* v_xs_2364_; lean_object* v___x_2365_; lean_object* v___f_2366_; lean_object* v_b_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; 
v___f_2360_ = ((lean_object*)(l_Lean_Meta_Closure_mkBinding___closed__0));
v___x_2361_ = ((lean_object*)(l_Lean_Meta_Closure_mkBinding___closed__10));
v_sz_2362_ = lean_array_size(v_decls_2358_);
v___x_2363_ = ((size_t)0ULL);
lean_inc_ref_n(v_decls_2358_, 2);
v_xs_2364_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2361_, v___f_2360_, v_sz_2362_, v___x_2363_, v_decls_2358_);
v___x_2365_ = lean_box(v_isLambda_2357_);
lean_inc(v_xs_2364_);
v___f_2366_ = lean_alloc_closure((void*)(l_Lean_Meta_Closure_mkBinding___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2366_, 0, v_decls_2358_);
lean_closure_set(v___f_2366_, 1, v_xs_2364_);
lean_closure_set(v___f_2366_, 2, v___x_2365_);
v_b_2367_ = lean_expr_abstract(v_b_2359_, v_xs_2364_);
lean_dec(v_xs_2364_);
v___x_2368_ = lean_array_get_size(v_decls_2358_);
lean_dec_ref(v_decls_2358_);
v___x_2369_ = l_Nat_foldRev___redArg(v___x_2368_, v___f_2366_, v_b_2367_);
return v___x_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkBinding___boxed(lean_object* v_isLambda_2370_, lean_object* v_decls_2371_, lean_object* v_b_2372_){
_start:
{
uint8_t v_isLambda_boxed_2373_; lean_object* v_res_2374_; 
v_isLambda_boxed_2373_ = lean_unbox(v_isLambda_2370_);
v_res_2374_ = l_Lean_Meta_Closure_mkBinding(v_isLambda_boxed_2373_, v_decls_2371_, v_b_2372_);
lean_dec_ref(v_b_2372_);
return v_res_2374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(size_t v_sz_2375_, size_t v_i_2376_, lean_object* v_bs_2377_){
_start:
{
uint8_t v___x_2378_; 
v___x_2378_ = lean_usize_dec_lt(v_i_2376_, v_sz_2375_);
if (v___x_2378_ == 0)
{
return v_bs_2377_;
}
else
{
lean_object* v_v_2379_; lean_object* v___x_2380_; lean_object* v_bs_x27_2381_; lean_object* v___x_2382_; size_t v___x_2383_; size_t v___x_2384_; lean_object* v___x_2385_; 
v_v_2379_ = lean_array_uget(v_bs_2377_, v_i_2376_);
v___x_2380_ = lean_unsigned_to_nat(0u);
v_bs_x27_2381_ = lean_array_uset(v_bs_2377_, v_i_2376_, v___x_2380_);
v___x_2382_ = l_Lean_LocalDecl_toExpr(v_v_2379_);
v___x_2383_ = ((size_t)1ULL);
v___x_2384_ = lean_usize_add(v_i_2376_, v___x_2383_);
v___x_2385_ = lean_array_uset(v_bs_x27_2381_, v_i_2376_, v___x_2382_);
v_i_2376_ = v___x_2384_;
v_bs_2377_ = v___x_2385_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0___boxed(lean_object* v_sz_2387_, lean_object* v_i_2388_, lean_object* v_bs_2389_){
_start:
{
size_t v_sz_boxed_2390_; size_t v_i_boxed_2391_; lean_object* v_res_2392_; 
v_sz_boxed_2390_ = lean_unbox_usize(v_sz_2387_);
lean_dec(v_sz_2387_);
v_i_boxed_2391_ = lean_unbox_usize(v_i_2388_);
lean_dec(v_i_2388_);
v_res_2392_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(v_sz_boxed_2390_, v_i_boxed_2391_, v_bs_2389_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(lean_object* v_decls_2393_, lean_object* v_xs_2394_, lean_object* v_x_2395_, lean_object* v_x_2396_){
_start:
{
lean_object* v_zero_2397_; uint8_t v_isZero_2398_; 
v_zero_2397_ = lean_unsigned_to_nat(0u);
v_isZero_2398_ = lean_nat_dec_eq(v_x_2395_, v_zero_2397_);
if (v_isZero_2398_ == 1)
{
lean_dec(v_x_2395_);
return v_x_2396_;
}
else
{
lean_object* v_one_2399_; lean_object* v_n_2400_; lean_object* v_decl_2401_; 
v_one_2399_ = lean_unsigned_to_nat(1u);
v_n_2400_ = lean_nat_sub(v_x_2395_, v_one_2399_);
lean_dec(v_x_2395_);
v_decl_2401_ = lean_array_fget_borrowed(v_decls_2393_, v_n_2400_);
if (lean_obj_tag(v_decl_2401_) == 0)
{
lean_object* v_userName_2402_; lean_object* v_type_2403_; uint8_t v_bi_2404_; lean_object* v_ty_2405_; lean_object* v___x_2406_; 
v_userName_2402_ = lean_ctor_get(v_decl_2401_, 2);
v_type_2403_ = lean_ctor_get(v_decl_2401_, 3);
v_bi_2404_ = lean_ctor_get_uint8(v_decl_2401_, sizeof(void*)*4);
v_ty_2405_ = lean_expr_abstract_range(v_type_2403_, v_n_2400_, v_xs_2394_);
lean_inc(v_userName_2402_);
v___x_2406_ = l_Lean_mkLambda(v_userName_2402_, v_bi_2404_, v_ty_2405_, v_x_2396_);
v_x_2395_ = v_n_2400_;
v_x_2396_ = v___x_2406_;
goto _start;
}
else
{
lean_object* v_userName_2408_; lean_object* v_type_2409_; lean_object* v_value_2410_; uint8_t v_nondep_2411_; uint8_t v___x_2412_; 
v_userName_2408_ = lean_ctor_get(v_decl_2401_, 2);
v_type_2409_ = lean_ctor_get(v_decl_2401_, 3);
v_value_2410_ = lean_ctor_get(v_decl_2401_, 4);
v_nondep_2411_ = lean_ctor_get_uint8(v_decl_2401_, sizeof(void*)*5);
v___x_2412_ = lean_expr_has_loose_bvar(v_x_2396_, v_zero_2397_);
if (v___x_2412_ == 0)
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_expr_lower_loose_bvars(v_x_2396_, v_one_2399_, v_one_2399_);
lean_dec_ref(v_x_2396_);
v_x_2395_ = v_n_2400_;
v_x_2396_ = v___x_2413_;
goto _start;
}
else
{
lean_object* v_ty_2415_; lean_object* v_val_2416_; lean_object* v___x_2417_; 
v_ty_2415_ = lean_expr_abstract_range(v_type_2409_, v_n_2400_, v_xs_2394_);
v_val_2416_ = lean_expr_abstract_range(v_value_2410_, v_n_2400_, v_xs_2394_);
lean_inc(v_userName_2408_);
v___x_2417_ = l_Lean_Expr_letE___override(v_userName_2408_, v_ty_2415_, v_val_2416_, v_x_2396_, v_nondep_2411_);
v_x_2395_ = v_n_2400_;
v_x_2396_ = v___x_2417_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1___boxed(lean_object* v_decls_2419_, lean_object* v_xs_2420_, lean_object* v_x_2421_, lean_object* v_x_2422_){
_start:
{
lean_object* v_res_2423_; 
v_res_2423_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2419_, v_xs_2420_, v_x_2421_, v_x_2422_);
lean_dec_ref(v_xs_2420_);
lean_dec_ref(v_decls_2419_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(lean_object* v_decls_2424_, lean_object* v_xs_2425_, lean_object* v_x_2426_, lean_object* v_x_2427_){
_start:
{
lean_object* v_zero_2428_; uint8_t v_isZero_2429_; 
v_zero_2428_ = lean_unsigned_to_nat(0u);
v_isZero_2429_ = lean_nat_dec_eq(v_x_2426_, v_zero_2428_);
if (v_isZero_2429_ == 1)
{
return v_x_2427_;
}
else
{
lean_object* v_one_2430_; lean_object* v_n_2431_; lean_object* v_decl_2432_; 
v_one_2430_ = lean_unsigned_to_nat(1u);
v_n_2431_ = lean_nat_sub(v_x_2426_, v_one_2430_);
v_decl_2432_ = lean_array_fget_borrowed(v_decls_2424_, v_n_2431_);
if (lean_obj_tag(v_decl_2432_) == 0)
{
lean_object* v_userName_2433_; lean_object* v_type_2434_; uint8_t v_bi_2435_; lean_object* v_ty_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; 
v_userName_2433_ = lean_ctor_get(v_decl_2432_, 2);
v_type_2434_ = lean_ctor_get(v_decl_2432_, 3);
v_bi_2435_ = lean_ctor_get_uint8(v_decl_2432_, sizeof(void*)*4);
v_ty_2436_ = lean_expr_abstract_range(v_type_2434_, v_n_2431_, v_xs_2425_);
lean_inc(v_userName_2433_);
v___x_2437_ = l_Lean_mkLambda(v_userName_2433_, v_bi_2435_, v_ty_2436_, v_x_2427_);
v___x_2438_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2424_, v_xs_2425_, v_n_2431_, v___x_2437_);
return v___x_2438_;
}
else
{
lean_object* v_userName_2439_; lean_object* v_type_2440_; lean_object* v_value_2441_; uint8_t v_nondep_2442_; uint8_t v___x_2443_; 
v_userName_2439_ = lean_ctor_get(v_decl_2432_, 2);
v_type_2440_ = lean_ctor_get(v_decl_2432_, 3);
v_value_2441_ = lean_ctor_get(v_decl_2432_, 4);
v_nondep_2442_ = lean_ctor_get_uint8(v_decl_2432_, sizeof(void*)*5);
v___x_2443_ = lean_expr_has_loose_bvar(v_x_2427_, v_zero_2428_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2444_ = lean_expr_lower_loose_bvars(v_x_2427_, v_one_2430_, v_one_2430_);
lean_dec_ref(v_x_2427_);
v___x_2445_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2424_, v_xs_2425_, v_n_2431_, v___x_2444_);
return v___x_2445_;
}
else
{
lean_object* v_ty_2446_; lean_object* v_val_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v_ty_2446_ = lean_expr_abstract_range(v_type_2440_, v_n_2431_, v_xs_2425_);
v_val_2447_ = lean_expr_abstract_range(v_value_2441_, v_n_2431_, v_xs_2425_);
lean_inc(v_userName_2439_);
v___x_2448_ = l_Lean_Expr_letE___override(v_userName_2439_, v_ty_2446_, v_val_2447_, v_x_2427_, v_nondep_2442_);
v___x_2449_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1_spec__1(v_decls_2424_, v_xs_2425_, v_n_2431_, v___x_2448_);
return v___x_2449_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1___boxed(lean_object* v_decls_2450_, lean_object* v_xs_2451_, lean_object* v_x_2452_, lean_object* v_x_2453_){
_start:
{
lean_object* v_res_2454_; 
v_res_2454_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(v_decls_2450_, v_xs_2451_, v_x_2452_, v_x_2453_);
lean_dec(v_x_2452_);
lean_dec_ref(v_xs_2451_);
lean_dec_ref(v_decls_2450_);
return v_res_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkLambda(lean_object* v_decls_2455_, lean_object* v_b_2456_){
_start:
{
size_t v_sz_2457_; size_t v___x_2458_; lean_object* v_xs_2459_; lean_object* v_b_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; 
v_sz_2457_ = lean_array_size(v_decls_2455_);
v___x_2458_ = ((size_t)0ULL);
lean_inc_ref(v_decls_2455_);
v_xs_2459_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(v_sz_2457_, v___x_2458_, v_decls_2455_);
v_b_2460_ = lean_expr_abstract(v_b_2456_, v_xs_2459_);
v___x_2461_ = lean_array_get_size(v_decls_2455_);
v___x_2462_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkLambda_spec__1(v_decls_2455_, v_xs_2459_, v___x_2461_, v_b_2460_);
lean_dec_ref(v_xs_2459_);
lean_dec_ref(v_decls_2455_);
return v___x_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkLambda___boxed(lean_object* v_decls_2463_, lean_object* v_b_2464_){
_start:
{
lean_object* v_res_2465_; 
v_res_2465_ = l_Lean_Meta_Closure_mkLambda(v_decls_2463_, v_b_2464_);
lean_dec_ref(v_b_2464_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(lean_object* v_decls_2466_, lean_object* v_xs_2467_, lean_object* v_x_2468_, lean_object* v_x_2469_){
_start:
{
lean_object* v_zero_2470_; uint8_t v_isZero_2471_; 
v_zero_2470_ = lean_unsigned_to_nat(0u);
v_isZero_2471_ = lean_nat_dec_eq(v_x_2468_, v_zero_2470_);
if (v_isZero_2471_ == 1)
{
lean_dec(v_x_2468_);
return v_x_2469_;
}
else
{
lean_object* v_one_2472_; lean_object* v_n_2473_; lean_object* v_decl_2474_; 
v_one_2472_ = lean_unsigned_to_nat(1u);
v_n_2473_ = lean_nat_sub(v_x_2468_, v_one_2472_);
lean_dec(v_x_2468_);
v_decl_2474_ = lean_array_fget_borrowed(v_decls_2466_, v_n_2473_);
if (lean_obj_tag(v_decl_2474_) == 0)
{
lean_object* v_userName_2475_; lean_object* v_type_2476_; uint8_t v_bi_2477_; lean_object* v_ty_2478_; lean_object* v___x_2479_; 
v_userName_2475_ = lean_ctor_get(v_decl_2474_, 2);
v_type_2476_ = lean_ctor_get(v_decl_2474_, 3);
v_bi_2477_ = lean_ctor_get_uint8(v_decl_2474_, sizeof(void*)*4);
v_ty_2478_ = lean_expr_abstract_range(v_type_2476_, v_n_2473_, v_xs_2467_);
lean_inc(v_userName_2475_);
v___x_2479_ = l_Lean_mkForall(v_userName_2475_, v_bi_2477_, v_ty_2478_, v_x_2469_);
v_x_2468_ = v_n_2473_;
v_x_2469_ = v___x_2479_;
goto _start;
}
else
{
lean_object* v_userName_2481_; lean_object* v_type_2482_; lean_object* v_value_2483_; uint8_t v_nondep_2484_; uint8_t v___x_2485_; 
v_userName_2481_ = lean_ctor_get(v_decl_2474_, 2);
v_type_2482_ = lean_ctor_get(v_decl_2474_, 3);
v_value_2483_ = lean_ctor_get(v_decl_2474_, 4);
v_nondep_2484_ = lean_ctor_get_uint8(v_decl_2474_, sizeof(void*)*5);
v___x_2485_ = lean_expr_has_loose_bvar(v_x_2469_, v_zero_2470_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; 
v___x_2486_ = lean_expr_lower_loose_bvars(v_x_2469_, v_one_2472_, v_one_2472_);
lean_dec_ref(v_x_2469_);
v_x_2468_ = v_n_2473_;
v_x_2469_ = v___x_2486_;
goto _start;
}
else
{
lean_object* v_ty_2488_; lean_object* v_val_2489_; lean_object* v___x_2490_; 
v_ty_2488_ = lean_expr_abstract_range(v_type_2482_, v_n_2473_, v_xs_2467_);
v_val_2489_ = lean_expr_abstract_range(v_value_2483_, v_n_2473_, v_xs_2467_);
lean_inc(v_userName_2481_);
v___x_2490_ = l_Lean_Expr_letE___override(v_userName_2481_, v_ty_2488_, v_val_2489_, v_x_2469_, v_nondep_2484_);
v_x_2468_ = v_n_2473_;
v_x_2469_ = v___x_2490_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0___boxed(lean_object* v_decls_2492_, lean_object* v_xs_2493_, lean_object* v_x_2494_, lean_object* v_x_2495_){
_start:
{
lean_object* v_res_2496_; 
v_res_2496_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2492_, v_xs_2493_, v_x_2494_, v_x_2495_);
lean_dec_ref(v_xs_2493_);
lean_dec_ref(v_decls_2492_);
return v_res_2496_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(lean_object* v_decls_2497_, lean_object* v_xs_2498_, lean_object* v_x_2499_, lean_object* v_x_2500_){
_start:
{
lean_object* v_zero_2501_; uint8_t v_isZero_2502_; 
v_zero_2501_ = lean_unsigned_to_nat(0u);
v_isZero_2502_ = lean_nat_dec_eq(v_x_2499_, v_zero_2501_);
if (v_isZero_2502_ == 1)
{
return v_x_2500_;
}
else
{
lean_object* v_one_2503_; lean_object* v_n_2504_; lean_object* v_decl_2505_; 
v_one_2503_ = lean_unsigned_to_nat(1u);
v_n_2504_ = lean_nat_sub(v_x_2499_, v_one_2503_);
v_decl_2505_ = lean_array_fget_borrowed(v_decls_2497_, v_n_2504_);
if (lean_obj_tag(v_decl_2505_) == 0)
{
lean_object* v_userName_2506_; lean_object* v_type_2507_; uint8_t v_bi_2508_; lean_object* v_ty_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v_userName_2506_ = lean_ctor_get(v_decl_2505_, 2);
v_type_2507_ = lean_ctor_get(v_decl_2505_, 3);
v_bi_2508_ = lean_ctor_get_uint8(v_decl_2505_, sizeof(void*)*4);
v_ty_2509_ = lean_expr_abstract_range(v_type_2507_, v_n_2504_, v_xs_2498_);
lean_inc(v_userName_2506_);
v___x_2510_ = l_Lean_mkForall(v_userName_2506_, v_bi_2508_, v_ty_2509_, v_x_2500_);
v___x_2511_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2497_, v_xs_2498_, v_n_2504_, v___x_2510_);
return v___x_2511_;
}
else
{
lean_object* v_userName_2512_; lean_object* v_type_2513_; lean_object* v_value_2514_; uint8_t v_nondep_2515_; uint8_t v___x_2516_; 
v_userName_2512_ = lean_ctor_get(v_decl_2505_, 2);
v_type_2513_ = lean_ctor_get(v_decl_2505_, 3);
v_value_2514_ = lean_ctor_get(v_decl_2505_, 4);
v_nondep_2515_ = lean_ctor_get_uint8(v_decl_2505_, sizeof(void*)*5);
v___x_2516_ = lean_expr_has_loose_bvar(v_x_2500_, v_zero_2501_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; lean_object* v___x_2518_; 
v___x_2517_ = lean_expr_lower_loose_bvars(v_x_2500_, v_one_2503_, v_one_2503_);
lean_dec_ref(v_x_2500_);
v___x_2518_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2497_, v_xs_2498_, v_n_2504_, v___x_2517_);
return v___x_2518_;
}
else
{
lean_object* v_ty_2519_; lean_object* v_val_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v_ty_2519_ = lean_expr_abstract_range(v_type_2513_, v_n_2504_, v_xs_2498_);
v_val_2520_ = lean_expr_abstract_range(v_value_2514_, v_n_2504_, v_xs_2498_);
lean_inc(v_userName_2512_);
v___x_2521_ = l_Lean_Expr_letE___override(v_userName_2512_, v_ty_2519_, v_val_2520_, v_x_2500_, v_nondep_2515_);
v___x_2522_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0_spec__0(v_decls_2497_, v_xs_2498_, v_n_2504_, v___x_2521_);
return v___x_2522_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0___boxed(lean_object* v_decls_2523_, lean_object* v_xs_2524_, lean_object* v_x_2525_, lean_object* v_x_2526_){
_start:
{
lean_object* v_res_2527_; 
v_res_2527_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(v_decls_2523_, v_xs_2524_, v_x_2525_, v_x_2526_);
lean_dec(v_x_2525_);
lean_dec_ref(v_xs_2524_);
lean_dec_ref(v_decls_2523_);
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkForall(lean_object* v_decls_2528_, lean_object* v_b_2529_){
_start:
{
size_t v_sz_2530_; size_t v___x_2531_; lean_object* v_xs_2532_; lean_object* v_b_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; 
v_sz_2530_ = lean_array_size(v_decls_2528_);
v___x_2531_ = ((size_t)0ULL);
lean_inc_ref(v_decls_2528_);
v_xs_2532_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Closure_mkLambda_spec__0(v_sz_2530_, v___x_2531_, v_decls_2528_);
v_b_2533_ = lean_expr_abstract(v_b_2529_, v_xs_2532_);
v___x_2534_ = lean_array_get_size(v_decls_2528_);
v___x_2535_ = l_Nat_foldRev___at___00Lean_Meta_Closure_mkForall_spec__0(v_decls_2528_, v_xs_2532_, v___x_2534_, v_b_2533_);
lean_dec_ref(v_xs_2532_);
lean_dec_ref(v_decls_2528_);
return v___x_2535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkForall___boxed(lean_object* v_decls_2536_, lean_object* v_b_2537_){
_start:
{
lean_object* v_res_2538_; 
v_res_2538_ = l_Lean_Meta_Closure_mkForall(v_decls_2536_, v_b_2537_);
lean_dec_ref(v_b_2537_);
return v_res_2538_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2539_; 
v___x_2539_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2539_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2540_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2540_);
return v___x_2541_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg(){
_start:
{
lean_object* v___x_2543_; 
v___x_2543_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__1);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___boxed(lean_object* v___dummy_2544_){
_start:
{
lean_object* v_res_2545_; 
v_res_2545_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg();
return v_res_2545_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2546_; 
v___x_2546_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg();
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1(lean_object* v_00_u03b2_2547_){
_start:
{
lean_object* v___x_2548_; 
v___x_2548_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0);
return v___x_2548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(lean_object* v_a_2549_, lean_object* v_cache_2550_, lean_object* v_a_x3f_2551_){
_start:
{
lean_object* v___x_2553_; lean_object* v_mctx_2554_; lean_object* v_zetaDeltaFVarIds_2555_; lean_object* v_postponed_2556_; lean_object* v_diag_2557_; lean_object* v___x_2559_; uint8_t v_isShared_2560_; uint8_t v_isSharedCheck_2567_; 
v___x_2553_ = lean_st_ref_take(v_a_2549_);
v_mctx_2554_ = lean_ctor_get(v___x_2553_, 0);
v_zetaDeltaFVarIds_2555_ = lean_ctor_get(v___x_2553_, 2);
v_postponed_2556_ = lean_ctor_get(v___x_2553_, 3);
v_diag_2557_ = lean_ctor_get(v___x_2553_, 4);
v_isSharedCheck_2567_ = !lean_is_exclusive(v___x_2553_);
if (v_isSharedCheck_2567_ == 0)
{
lean_object* v_unused_2568_; 
v_unused_2568_ = lean_ctor_get(v___x_2553_, 1);
lean_dec(v_unused_2568_);
v___x_2559_ = v___x_2553_;
v_isShared_2560_ = v_isSharedCheck_2567_;
goto v_resetjp_2558_;
}
else
{
lean_inc(v_diag_2557_);
lean_inc(v_postponed_2556_);
lean_inc(v_zetaDeltaFVarIds_2555_);
lean_inc(v_mctx_2554_);
lean_dec(v___x_2553_);
v___x_2559_ = lean_box(0);
v_isShared_2560_ = v_isSharedCheck_2567_;
goto v_resetjp_2558_;
}
v_resetjp_2558_:
{
lean_object* v___x_2561_; lean_object* v___x_2563_; 
v___x_2561_ = lean_box(0);
if (v_isShared_2560_ == 0)
{
lean_ctor_set(v___x_2559_, 1, v_cache_2550_);
v___x_2563_ = v___x_2559_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v_mctx_2554_);
lean_ctor_set(v_reuseFailAlloc_2566_, 1, v_cache_2550_);
lean_ctor_set(v_reuseFailAlloc_2566_, 2, v_zetaDeltaFVarIds_2555_);
lean_ctor_set(v_reuseFailAlloc_2566_, 3, v_postponed_2556_);
lean_ctor_set(v_reuseFailAlloc_2566_, 4, v_diag_2557_);
v___x_2563_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2564_ = lean_st_ref_put(v_a_2549_, v___x_2563_);
v___x_2565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2561_);
return v___x_2565_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0___boxed(lean_object* v_a_2569_, lean_object* v_cache_2570_, lean_object* v_a_x3f_2571_, lean_object* v___y_2572_){
_start:
{
lean_object* v_res_2573_; 
v_res_2573_ = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(v_a_2569_, v_cache_2570_, v_a_x3f_2571_);
lean_dec(v_a_x3f_2571_);
lean_dec(v_a_2569_);
return v_res_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(lean_object* v_a_2574_, lean_object* v_zetaDeltaFVarIds_2575_, lean_object* v_a_x3f_2576_){
_start:
{
lean_object* v___x_2578_; lean_object* v_mctx_2579_; lean_object* v_cache_2580_; lean_object* v_postponed_2581_; lean_object* v_diag_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2592_; 
v___x_2578_ = lean_st_ref_take(v_a_2574_);
v_mctx_2579_ = lean_ctor_get(v___x_2578_, 0);
v_cache_2580_ = lean_ctor_get(v___x_2578_, 1);
v_postponed_2581_ = lean_ctor_get(v___x_2578_, 3);
v_diag_2582_ = lean_ctor_get(v___x_2578_, 4);
v_isSharedCheck_2592_ = !lean_is_exclusive(v___x_2578_);
if (v_isSharedCheck_2592_ == 0)
{
lean_object* v_unused_2593_; 
v_unused_2593_ = lean_ctor_get(v___x_2578_, 2);
lean_dec(v_unused_2593_);
v___x_2584_ = v___x_2578_;
v_isShared_2585_ = v_isSharedCheck_2592_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_diag_2582_);
lean_inc(v_postponed_2581_);
lean_inc(v_cache_2580_);
lean_inc(v_mctx_2579_);
lean_dec(v___x_2578_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2592_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___x_2586_; lean_object* v___x_2588_; 
v___x_2586_ = lean_box(0);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 2, v_zetaDeltaFVarIds_2575_);
v___x_2588_ = v___x_2584_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v_mctx_2579_);
lean_ctor_set(v_reuseFailAlloc_2591_, 1, v_cache_2580_);
lean_ctor_set(v_reuseFailAlloc_2591_, 2, v_zetaDeltaFVarIds_2575_);
lean_ctor_set(v_reuseFailAlloc_2591_, 3, v_postponed_2581_);
lean_ctor_set(v_reuseFailAlloc_2591_, 4, v_diag_2582_);
v___x_2588_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = lean_st_ref_put(v_a_2574_, v___x_2588_);
v___x_2590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2586_);
return v___x_2590_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1___boxed(lean_object* v_a_2594_, lean_object* v_zetaDeltaFVarIds_2595_, lean_object* v_a_x3f_2596_, lean_object* v___y_2597_){
_start:
{
lean_object* v_res_2598_; 
v_res_2598_ = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(v_a_2594_, v_zetaDeltaFVarIds_2595_, v_a_x3f_2596_);
lean_dec(v_a_x3f_2596_);
lean_dec(v_a_2594_);
return v_res_2598_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2599_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_2602_; 
v___x_2602_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___closed__0);
return v___x_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg();
return v_res_2604_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0(void){
_start:
{
lean_object* v___x_2605_; 
v___x_2605_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0___redArg();
return v___x_2605_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1(void){
_start:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2606_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_2607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2606_);
return v___x_2607_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2(void){
_start:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2608_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1);
v___x_2609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2609_, 0, v___x_2608_);
lean_ctor_set(v___x_2609_, 1, v___x_2608_);
return v___x_2609_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3(void){
_start:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2610_ = lean_unsigned_to_nat(0u);
v___x_2611_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1);
v___x_2612_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2611_);
lean_ctor_set(v___x_2612_, 1, v___x_2611_);
lean_ctor_set(v___x_2612_, 2, v___x_2610_);
return v___x_2612_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4(void){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2613_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0);
v___x_2614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2613_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
return v___x_2614_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5(void){
_start:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2615_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___closed__0);
v___x_2616_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__4);
v___x_2617_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__3);
v___x_2618_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__2);
v___x_2619_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__1);
v___x_2620_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
v___x_2621_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2621_, 0, v___x_2620_);
lean_ctor_set(v___x_2621_, 1, v___x_2619_);
lean_ctor_set(v___x_2621_, 2, v___x_2618_);
lean_ctor_set(v___x_2621_, 3, v___x_2619_);
lean_ctor_set(v___x_2621_, 4, v___x_2619_);
lean_ctor_set(v___x_2621_, 5, v___x_2619_);
lean_ctor_set(v___x_2621_, 6, v___x_2617_);
lean_ctor_set(v___x_2621_, 7, v___x_2616_);
lean_ctor_set(v___x_2621_, 8, v___x_2615_);
return v___x_2621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux(lean_object* v_type_2622_, lean_object* v_value_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v_cache_2633_; lean_object* v_a_2635_; lean_object* v___x_2646_; lean_object* v_mctx_2647_; lean_object* v_zetaDeltaFVarIds_2648_; lean_object* v_postponed_2649_; lean_object* v_diag_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2716_; 
v___x_2631_ = lean_box(1);
v___x_2632_ = lean_st_ref_get(v_a_2627_);
v_cache_2633_ = lean_ctor_get(v___x_2632_, 1);
lean_inc_ref(v_cache_2633_);
lean_dec(v___x_2632_);
v___x_2646_ = lean_st_ref_take(v_a_2627_);
v_mctx_2647_ = lean_ctor_get(v___x_2646_, 0);
v_zetaDeltaFVarIds_2648_ = lean_ctor_get(v___x_2646_, 2);
v_postponed_2649_ = lean_ctor_get(v___x_2646_, 3);
v_diag_2650_ = lean_ctor_get(v___x_2646_, 4);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___x_2646_);
if (v_isSharedCheck_2716_ == 0)
{
lean_object* v_unused_2717_; 
v_unused_2717_ = lean_ctor_get(v___x_2646_, 1);
lean_dec(v_unused_2717_);
v___x_2652_ = v___x_2646_;
v_isShared_2653_ = v_isSharedCheck_2716_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_diag_2650_);
lean_inc(v_postponed_2649_);
lean_inc(v_zetaDeltaFVarIds_2648_);
lean_inc(v_mctx_2647_);
lean_dec(v___x_2646_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2716_;
goto v_resetjp_2651_;
}
v___jp_2634_:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2644_; 
v___x_2636_ = lean_box(0);
v___x_2637_ = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(v_a_2627_, v_cache_2633_, v___x_2636_);
v_isSharedCheck_2644_ = !lean_is_exclusive(v___x_2637_);
if (v_isSharedCheck_2644_ == 0)
{
lean_object* v_unused_2645_; 
v_unused_2645_ = lean_ctor_get(v___x_2637_, 0);
lean_dec(v_unused_2645_);
v___x_2639_ = v___x_2637_;
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
else
{
lean_dec(v___x_2637_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2642_; 
if (v_isShared_2640_ == 0)
{
lean_ctor_set_tag(v___x_2639_, 1);
lean_ctor_set(v___x_2639_, 0, v_a_2635_);
v___x_2642_ = v___x_2639_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v_a_2635_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
}
}
}
v_resetjp_2651_:
{
lean_object* v___x_2654_; lean_object* v___x_2656_; 
v___x_2654_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__5);
if (v_isShared_2653_ == 0)
{
lean_ctor_set(v___x_2652_, 1, v___x_2654_);
v___x_2656_ = v___x_2652_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v_mctx_2647_);
lean_ctor_set(v_reuseFailAlloc_2715_, 1, v___x_2654_);
lean_ctor_set(v_reuseFailAlloc_2715_, 2, v_zetaDeltaFVarIds_2648_);
lean_ctor_set(v_reuseFailAlloc_2715_, 3, v_postponed_2649_);
lean_ctor_set(v_reuseFailAlloc_2715_, 4, v_diag_2650_);
v___x_2656_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2657_; lean_object* v_keyedConfig_2658_; lean_object* v_zetaDeltaSet_2659_; lean_object* v_lctx_2660_; lean_object* v_localInstances_2661_; lean_object* v_defEqCtx_x3f_2662_; lean_object* v_synthPendingDepth_2663_; lean_object* v_customCanUnfoldPredicate_x3f_2664_; uint8_t v_univApprox_2665_; uint8_t v_inTypeClassResolution_2666_; uint8_t v_cacheInferType_2667_; uint8_t v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v_mctx_2671_; lean_object* v_cache_2672_; lean_object* v_zetaDeltaFVarIds_2673_; lean_object* v_postponed_2674_; lean_object* v_diag_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2714_; 
v___x_2657_ = lean_st_ref_put(v_a_2627_, v___x_2656_);
v_keyedConfig_2658_ = lean_ctor_get(v_a_2626_, 0);
v_zetaDeltaSet_2659_ = lean_ctor_get(v_a_2626_, 1);
v_lctx_2660_ = lean_ctor_get(v_a_2626_, 2);
v_localInstances_2661_ = lean_ctor_get(v_a_2626_, 3);
v_defEqCtx_x3f_2662_ = lean_ctor_get(v_a_2626_, 4);
v_synthPendingDepth_2663_ = lean_ctor_get(v_a_2626_, 5);
v_customCanUnfoldPredicate_x3f_2664_ = lean_ctor_get(v_a_2626_, 6);
v_univApprox_2665_ = lean_ctor_get_uint8(v_a_2626_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2666_ = lean_ctor_get_uint8(v_a_2626_, sizeof(void*)*7 + 2);
v_cacheInferType_2667_ = lean_ctor_get_uint8(v_a_2626_, sizeof(void*)*7 + 3);
v___x_2668_ = 1;
lean_inc(v_customCanUnfoldPredicate_x3f_2664_);
lean_inc(v_synthPendingDepth_2663_);
lean_inc(v_defEqCtx_x3f_2662_);
lean_inc_ref(v_localInstances_2661_);
lean_inc_ref(v_lctx_2660_);
lean_inc(v_zetaDeltaSet_2659_);
lean_inc_ref(v_keyedConfig_2658_);
v___x_2669_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2669_, 0, v_keyedConfig_2658_);
lean_ctor_set(v___x_2669_, 1, v_zetaDeltaSet_2659_);
lean_ctor_set(v___x_2669_, 2, v_lctx_2660_);
lean_ctor_set(v___x_2669_, 3, v_localInstances_2661_);
lean_ctor_set(v___x_2669_, 4, v_defEqCtx_x3f_2662_);
lean_ctor_set(v___x_2669_, 5, v_synthPendingDepth_2663_);
lean_ctor_set(v___x_2669_, 6, v_customCanUnfoldPredicate_x3f_2664_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*7, v___x_2668_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*7 + 1, v_univApprox_2665_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2666_);
lean_ctor_set_uint8(v___x_2669_, sizeof(void*)*7 + 3, v_cacheInferType_2667_);
v___x_2670_ = lean_st_ref_take(v_a_2627_);
v_mctx_2671_ = lean_ctor_get(v___x_2670_, 0);
v_cache_2672_ = lean_ctor_get(v___x_2670_, 1);
v_zetaDeltaFVarIds_2673_ = lean_ctor_get(v___x_2670_, 2);
v_postponed_2674_ = lean_ctor_get(v___x_2670_, 3);
v_diag_2675_ = lean_ctor_get(v___x_2670_, 4);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2670_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2677_ = v___x_2670_;
v_isShared_2678_ = v_isSharedCheck_2714_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_diag_2675_);
lean_inc(v_postponed_2674_);
lean_inc(v_zetaDeltaFVarIds_2673_);
lean_inc(v_cache_2672_);
lean_inc(v_mctx_2671_);
lean_dec(v___x_2670_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2714_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v_a_2680_; lean_object* v___x_2684_; 
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 2, v___x_2631_);
v___x_2684_ = v___x_2677_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_mctx_2671_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_cache_2672_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2713_, 3, v_postponed_2674_);
lean_ctor_set(v_reuseFailAlloc_2713_, 4, v_diag_2675_);
v___x_2684_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2683_;
}
v___jp_2679_:
{
lean_object* v___x_2681_; lean_object* v___x_2682_; 
v___x_2681_ = lean_box(0);
v___x_2682_ = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(v_a_2627_, v_zetaDeltaFVarIds_2673_, v___x_2681_);
lean_dec_ref(v___x_2682_);
v_a_2635_ = v_a_2680_;
goto v___jp_2634_;
}
v_reusejp_2683_:
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_st_ref_put(v_a_2627_, v___x_2684_);
v___x_2686_ = l_Lean_Meta_Closure_collectExpr(v_type_2622_, v_a_2624_, v_a_2625_, v___x_2669_, v_a_2627_, v_a_2628_, v_a_2629_);
if (lean_ptr_tag(v___x_2686_) == 0)
{
lean_object* v_a_2687_; lean_object* v___x_2688_; 
v_a_2687_ = lean_ctor_get(v___x_2686_, 0);
lean_inc(v_a_2687_);
lean_dec_ref_known(v___x_2686_, 1);
v___x_2688_ = l_Lean_Meta_Closure_collectExpr(v_value_2623_, v_a_2624_, v_a_2625_, v___x_2669_, v_a_2627_, v_a_2628_, v_a_2629_);
if (lean_ptr_tag(v___x_2688_) == 0)
{
lean_object* v_a_2689_; lean_object* v___x_2690_; 
v_a_2689_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_a_2689_);
lean_dec_ref_known(v___x_2688_, 1);
v___x_2690_ = l_Lean_Meta_Closure_process(v_a_2624_, v_a_2625_, v___x_2669_, v_a_2627_, v_a_2628_, v_a_2629_);
lean_dec_ref_known(v___x_2669_, 7);
if (lean_ptr_tag(v___x_2690_) == 0)
{
lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2708_; 
v_isSharedCheck_2708_ = !lean_is_exclusive(v___x_2690_);
if (v_isSharedCheck_2708_ == 0)
{
lean_object* v_unused_2709_; 
v_unused_2709_ = lean_ctor_get(v___x_2690_, 0);
lean_dec(v_unused_2709_);
v___x_2692_ = v___x_2690_;
v_isShared_2693_ = v_isSharedCheck_2708_;
goto v_resetjp_2691_;
}
else
{
lean_dec(v___x_2690_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2708_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2694_; lean_object* v___x_2696_; 
v___x_2694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2694_, 0, v_a_2687_);
lean_ctor_set(v___x_2694_, 1, v_a_2689_);
lean_inc_ref(v___x_2694_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set_tag(v___x_2692_, 1);
lean_ctor_set(v___x_2692_, 0, v___x_2694_);
v___x_2696_ = v___x_2692_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v___x_2694_);
v___x_2696_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2705_; 
v___x_2697_ = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__1(v_a_2627_, v_zetaDeltaFVarIds_2673_, v___x_2696_);
lean_dec_ref(v___x_2697_);
v___x_2698_ = l_Lean_Meta_Closure_mkValueTypeClosureAux___lam__0(v_a_2627_, v_cache_2633_, v___x_2696_);
lean_dec_ref(v___x_2696_);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2698_);
if (v_isSharedCheck_2705_ == 0)
{
lean_object* v_unused_2706_; 
v_unused_2706_ = lean_ctor_get(v___x_2698_, 0);
lean_dec(v_unused_2706_);
v___x_2700_ = v___x_2698_;
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
else
{
lean_dec(v___x_2698_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2703_; 
if (v_isShared_2701_ == 0)
{
lean_ctor_set(v___x_2700_, 0, v___x_2694_);
v___x_2703_ = v___x_2700_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v___x_2694_);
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
else
{
lean_object* v_a_2710_; 
lean_dec(v_a_2689_);
lean_dec(v_a_2687_);
v_a_2710_ = lean_ctor_get(v___x_2690_, 0);
lean_inc(v_a_2710_);
lean_dec_ref_known(v___x_2690_, 1);
v_a_2680_ = v_a_2710_;
goto v___jp_2679_;
}
}
else
{
lean_object* v_a_2711_; 
lean_dec(v_a_2687_);
lean_dec_ref_known(v___x_2669_, 7);
v_a_2711_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_a_2711_);
lean_dec_ref_known(v___x_2688_, 1);
v_a_2680_ = v_a_2711_;
goto v___jp_2679_;
}
}
else
{
lean_object* v_a_2712_; 
lean_dec_ref_known(v___x_2669_, 7);
lean_dec_ref(v_value_2623_);
v_a_2712_ = lean_ctor_get(v___x_2686_, 0);
lean_inc(v_a_2712_);
lean_dec_ref_known(v___x_2686_, 1);
v_a_2680_ = v_a_2712_;
goto v___jp_2679_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosureAux___boxed(lean_object* v_type_2718_, lean_object* v_value_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Lean_Meta_Closure_mkValueTypeClosureAux(v_type_2718_, v_value_2719_, v_a_2720_, v_a_2721_, v_a_2722_, v_a_2723_, v_a_2724_, v_a_2725_);
lean_dec(v_a_2725_);
lean_dec_ref(v_a_2724_);
lean_dec(v_a_2723_);
lean_dec_ref(v_a_2722_);
lean_dec(v_a_2721_);
lean_dec_ref(v_a_2720_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0_spec__0(lean_object* v_00_u03b2_2728_){
_start:
{
lean_object* v___x_2729_; 
v___x_2729_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg(){
_start:
{
lean_object* v___x_2731_; 
v___x_2731_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
return v___x_2731_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg___boxed(lean_object* v___dummy_2732_){
_start:
{
lean_object* v_res_2733_; 
v_res_2733_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0___redArg();
return v_res_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__0(lean_object* v_00_u03b2_2734_){
_start:
{
lean_object* v___x_2735_; 
v___x_2735_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosureAux___closed__0);
return v___x_2735_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0(void){
_start:
{
lean_object* v___x_2736_; 
v___x_2736_ = l_instMonadEIO___redArg();
return v___x_2736_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(lean_object* v_msg_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_){
_start:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v_toApplicative_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2787_; 
v___x_2744_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0, &l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__0);
v___x_2745_ = l_StateRefT_x27_instMonad___redArg(v___x_2744_);
v_toApplicative_2746_ = lean_ctor_get(v___x_2745_, 0);
v_isSharedCheck_2787_ = !lean_is_exclusive(v___x_2745_);
if (v_isSharedCheck_2787_ == 0)
{
lean_object* v_unused_2788_; 
v_unused_2788_ = lean_ctor_get(v___x_2745_, 1);
lean_dec(v_unused_2788_);
v___x_2748_ = v___x_2745_;
v_isShared_2749_ = v_isSharedCheck_2787_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_toApplicative_2746_);
lean_dec(v___x_2745_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2787_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v_toFunctor_2750_; lean_object* v_toSeq_2751_; lean_object* v_toSeqLeft_2752_; lean_object* v_toSeqRight_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2785_; 
v_toFunctor_2750_ = lean_ctor_get(v_toApplicative_2746_, 0);
v_toSeq_2751_ = lean_ctor_get(v_toApplicative_2746_, 2);
v_toSeqLeft_2752_ = lean_ctor_get(v_toApplicative_2746_, 3);
v_toSeqRight_2753_ = lean_ctor_get(v_toApplicative_2746_, 4);
v_isSharedCheck_2785_ = !lean_is_exclusive(v_toApplicative_2746_);
if (v_isSharedCheck_2785_ == 0)
{
lean_object* v_unused_2786_; 
v_unused_2786_ = lean_ctor_get(v_toApplicative_2746_, 1);
lean_dec(v_unused_2786_);
v___x_2755_ = v_toApplicative_2746_;
v_isShared_2756_ = v_isSharedCheck_2785_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_toSeqRight_2753_);
lean_inc(v_toSeqLeft_2752_);
lean_inc(v_toSeq_2751_);
lean_inc(v_toFunctor_2750_);
lean_dec(v_toApplicative_2746_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2785_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___f_2757_; lean_object* v___f_2758_; lean_object* v___f_2759_; lean_object* v___f_2760_; lean_object* v___x_2761_; lean_object* v___f_2762_; lean_object* v___f_2763_; lean_object* v___f_2764_; lean_object* v___x_2766_; 
v___f_2757_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__1));
v___f_2758_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___closed__2));
lean_inc_ref(v_toFunctor_2750_);
v___f_2759_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2759_, 0, v_toFunctor_2750_);
v___f_2760_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2760_, 0, v_toFunctor_2750_);
v___x_2761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2761_, 0, v___f_2759_);
lean_ctor_set(v___x_2761_, 1, v___f_2760_);
v___f_2762_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2762_, 0, v_toSeqRight_2753_);
v___f_2763_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2763_, 0, v_toSeqLeft_2752_);
v___f_2764_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2764_, 0, v_toSeq_2751_);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 4, v___f_2762_);
lean_ctor_set(v___x_2755_, 3, v___f_2763_);
lean_ctor_set(v___x_2755_, 2, v___f_2764_);
lean_ctor_set(v___x_2755_, 1, v___f_2757_);
lean_ctor_set(v___x_2755_, 0, v___x_2761_);
v___x_2766_ = v___x_2755_;
goto v_reusejp_2765_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v___x_2761_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v___f_2757_);
lean_ctor_set(v_reuseFailAlloc_2784_, 2, v___f_2764_);
lean_ctor_set(v_reuseFailAlloc_2784_, 3, v___f_2763_);
lean_ctor_set(v_reuseFailAlloc_2784_, 4, v___f_2762_);
v___x_2766_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2765_;
}
v_reusejp_2765_:
{
lean_object* v___x_2768_; 
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 1, v___f_2758_);
lean_ctor_set(v___x_2748_, 0, v___x_2766_);
v___x_2768_ = v___x_2748_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2766_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v___f_2758_);
v___x_2768_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
lean_object* v___f_2769_; lean_object* v___f_2770_; lean_object* v___f_2771_; lean_object* v___f_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_9287__overap_2781_; lean_object* v___x_2782_; 
lean_inc_ref_n(v___x_2768_, 6);
v___f_2769_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2769_, 0, v___x_2768_);
v___f_2770_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2770_, 0, v___x_2768_);
v___f_2771_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_2771_, 0, v___x_2768_);
v___f_2772_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_2772_, 0, v___x_2768_);
v___x_2773_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_2773_, 0, lean_box(0));
lean_closure_set(v___x_2773_, 1, lean_box(0));
lean_closure_set(v___x_2773_, 2, v___x_2768_);
v___x_2774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2773_);
lean_ctor_set(v___x_2774_, 1, v___f_2769_);
v___x_2775_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_2775_, 0, lean_box(0));
lean_closure_set(v___x_2775_, 1, lean_box(0));
lean_closure_set(v___x_2775_, 2, v___x_2768_);
v___x_2776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2776_, 0, v___x_2774_);
lean_ctor_set(v___x_2776_, 1, v___x_2775_);
lean_ctor_set(v___x_2776_, 2, v___f_2770_);
lean_ctor_set(v___x_2776_, 3, v___f_2771_);
lean_ctor_set(v___x_2776_, 4, v___f_2772_);
v___x_2777_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_2777_, 0, lean_box(0));
lean_closure_set(v___x_2777_, 1, lean_box(0));
lean_closure_set(v___x_2777_, 2, v___x_2768_);
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2776_);
lean_ctor_set(v___x_2778_, 1, v___x_2777_);
v___x_2779_ = lean_box(0);
v___x_2780_ = l_instInhabitedOfMonad___redArg(v___x_2778_, v___x_2779_);
v___x_9287__overap_2781_ = lean_panic_fn_borrowed(v___x_2780_, v_msg_2739_);
lean_dec(v___x_2780_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2741_);
v___x_2782_ = lean_apply_4(v___x_9287__overap_2781_, v___y_2740_, v___y_2741_, v___y_2742_, lean_box(0));
return v___x_2782_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4___boxed(lean_object* v_msg_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(v_msg_2789_, v___y_2790_, v___y_2791_, v___y_2792_);
lean_dec(v___y_2792_);
lean_dec_ref(v___y_2791_);
return v_res_2794_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(lean_object* v_a_2795_, lean_object* v_x_2796_){
_start:
{
if (!lean_is_scalar(v_x_2796_))
{
lean_object* v_key_2798_; lean_object* v_tail_2799_; uint8_t v___x_2800_; 
v_key_2798_ = lean_ctor_get(v_x_2796_, 0);
v_tail_2799_ = lean_ctor_get(v_x_2796_, 2);
v___x_2800_ = l_Lean_instBEqFVarId_beq(v_key_2798_, v_a_2795_);
if (v___x_2800_ == 0)
{
v_x_2796_ = v_tail_2799_;
goto _start;
}
else
{
return v___x_2800_;
}
}
else
{
uint8_t v___x_2797_; 
v___x_2797_ = 0;
return v___x_2797_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg___boxed(lean_object* v_a_2802_, lean_object* v_x_2803_){
_start:
{
uint8_t v_res_2804_; lean_object* v_r_2805_; 
v_res_2804_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_2802_, v_x_2803_);
lean_dec(v_x_2803_);
lean_dec(v_a_2802_);
v_r_2805_ = lean_box(v_res_2804_);
return v_r_2805_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(lean_object* v_x_2806_, lean_object* v_x_2807_){
_start:
{
if (!lean_is_scalar(v_x_2807_))
{
lean_object* v_key_2808_; lean_object* v_value_2809_; lean_object* v_tail_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2833_; 
v_key_2808_ = lean_ctor_get(v_x_2807_, 0);
v_value_2809_ = lean_ctor_get(v_x_2807_, 1);
v_tail_2810_ = lean_ctor_get(v_x_2807_, 2);
v_isSharedCheck_2833_ = !lean_is_exclusive(v_x_2807_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2812_ = v_x_2807_;
v_isShared_2813_ = v_isSharedCheck_2833_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_tail_2810_);
lean_inc(v_value_2809_);
lean_inc(v_key_2808_);
lean_dec(v_x_2807_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2833_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v___x_2814_; uint64_t v___x_2815_; uint64_t v___x_2816_; uint64_t v___x_2817_; uint64_t v_fold_2818_; uint64_t v___x_2819_; uint64_t v___x_2820_; uint64_t v___x_2821_; size_t v___x_2822_; size_t v___x_2823_; size_t v___x_2824_; size_t v___x_2825_; size_t v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2829_; 
v___x_2814_ = lean_array_get_size(v_x_2806_);
v___x_2815_ = l_Lean_instHashableFVarId_hash(v_key_2808_);
v___x_2816_ = 32ULL;
v___x_2817_ = lean_uint64_shift_right(v___x_2815_, v___x_2816_);
v_fold_2818_ = lean_uint64_xor(v___x_2815_, v___x_2817_);
v___x_2819_ = 16ULL;
v___x_2820_ = lean_uint64_shift_right(v_fold_2818_, v___x_2819_);
v___x_2821_ = lean_uint64_xor(v_fold_2818_, v___x_2820_);
v___x_2822_ = lean_uint64_to_usize(v___x_2821_);
v___x_2823_ = lean_usize_of_nat(v___x_2814_);
v___x_2824_ = ((size_t)1ULL);
v___x_2825_ = lean_usize_sub(v___x_2823_, v___x_2824_);
v___x_2826_ = lean_usize_land(v___x_2822_, v___x_2825_);
v___x_2827_ = lean_array_uget_borrowed(v_x_2806_, v___x_2826_);
lean_inc(v___x_2827_);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 2, v___x_2827_);
v___x_2829_ = v___x_2812_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_key_2808_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_value_2809_);
lean_ctor_set(v_reuseFailAlloc_2832_, 2, v___x_2827_);
v___x_2829_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
lean_object* v___x_2830_; 
v___x_2830_ = lean_array_uset(v_x_2806_, v___x_2826_, v___x_2829_);
v_x_2806_ = v___x_2830_;
v_x_2807_ = v_tail_2810_;
goto _start;
}
}
}
else
{
return v_x_2806_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(lean_object* v_i_2834_, lean_object* v_source_2835_, lean_object* v_target_2836_){
_start:
{
lean_object* v___x_2837_; uint8_t v___x_2838_; 
v___x_2837_ = lean_array_get_size(v_source_2835_);
v___x_2838_ = lean_nat_dec_lt(v_i_2834_, v___x_2837_);
if (v___x_2838_ == 0)
{
lean_dec_ref(v_source_2835_);
lean_dec(v_i_2834_);
return v_target_2836_;
}
else
{
lean_object* v_xs_2839_; lean_object* v_es_2840_; lean_object* v___x_2841_; lean_object* v_source_2842_; lean_object* v_target_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; 
v_xs_2839_ = lean_ensure_exclusive_array(v_source_2835_);
v_es_2840_ = lean_array_fget_borrowed(v_xs_2839_, v_i_2834_);
v___x_2841_ = lean_box(0);
v_source_2842_ = lean_array_fset_exclusive_no_dec(v_xs_2839_, v_i_2834_, v___x_2841_);
v_target_2843_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(v_target_2836_, v_es_2840_);
v___x_2844_ = lean_unsigned_to_nat(1u);
v___x_2845_ = lean_nat_add(v_i_2834_, v___x_2844_);
lean_dec(v_i_2834_);
v_i_2834_ = v___x_2845_;
v_source_2835_ = v_source_2842_;
v_target_2836_ = v_target_2843_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(lean_object* v_data_2847_){
_start:
{
lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v_nbuckets_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; 
v___x_2848_ = lean_array_get_size(v_data_2847_);
v___x_2849_ = lean_unsigned_to_nat(2u);
v_nbuckets_2850_ = lean_nat_mul(v___x_2848_, v___x_2849_);
v___x_2851_ = lean_unsigned_to_nat(0u);
v___x_2852_ = lean_box(0);
v___x_2853_ = lean_mk_array(v_nbuckets_2850_, v___x_2852_);
v___x_2854_ = lean_array_propagate_mark(v_data_2847_, v___x_2853_);
v___x_2855_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(v___x_2851_, v_data_2847_, v___x_2854_);
return v___x_2855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(lean_object* v_m_2856_, lean_object* v_a_2857_, lean_object* v_b_2858_){
_start:
{
lean_object* v_size_2859_; lean_object* v_buckets_2860_; lean_object* v___x_2861_; uint64_t v___x_2862_; uint64_t v___x_2863_; uint64_t v___x_2864_; uint64_t v_fold_2865_; uint64_t v___x_2866_; uint64_t v___x_2867_; uint64_t v___x_2868_; size_t v___x_2869_; size_t v___x_2870_; size_t v___x_2871_; size_t v___x_2872_; size_t v___x_2873_; lean_object* v_bkt_2874_; uint8_t v___x_2875_; 
v_size_2859_ = lean_ctor_get(v_m_2856_, 0);
v_buckets_2860_ = lean_ctor_get(v_m_2856_, 1);
v___x_2861_ = lean_array_get_size(v_buckets_2860_);
v___x_2862_ = l_Lean_instHashableFVarId_hash(v_a_2857_);
v___x_2863_ = 32ULL;
v___x_2864_ = lean_uint64_shift_right(v___x_2862_, v___x_2863_);
v_fold_2865_ = lean_uint64_xor(v___x_2862_, v___x_2864_);
v___x_2866_ = 16ULL;
v___x_2867_ = lean_uint64_shift_right(v_fold_2865_, v___x_2866_);
v___x_2868_ = lean_uint64_xor(v_fold_2865_, v___x_2867_);
v___x_2869_ = lean_uint64_to_usize(v___x_2868_);
v___x_2870_ = lean_usize_of_nat(v___x_2861_);
v___x_2871_ = ((size_t)1ULL);
v___x_2872_ = lean_usize_sub(v___x_2870_, v___x_2871_);
v___x_2873_ = lean_usize_land(v___x_2869_, v___x_2872_);
v_bkt_2874_ = lean_array_uget_borrowed(v_buckets_2860_, v___x_2873_);
v___x_2875_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_2857_, v_bkt_2874_);
if (v___x_2875_ == 0)
{
lean_object* v___x_2877_; uint8_t v_isShared_2878_; uint8_t v_isSharedCheck_2896_; 
lean_inc_ref(v_buckets_2860_);
lean_inc(v_size_2859_);
v_isSharedCheck_2896_ = !lean_is_exclusive(v_m_2856_);
if (v_isSharedCheck_2896_ == 0)
{
lean_object* v_unused_2897_; lean_object* v_unused_2898_; 
v_unused_2897_ = lean_ctor_get(v_m_2856_, 1);
lean_dec(v_unused_2897_);
v_unused_2898_ = lean_ctor_get(v_m_2856_, 0);
lean_dec(v_unused_2898_);
v___x_2877_ = v_m_2856_;
v_isShared_2878_ = v_isSharedCheck_2896_;
goto v_resetjp_2876_;
}
else
{
lean_dec(v_m_2856_);
v___x_2877_ = lean_box(0);
v_isShared_2878_ = v_isSharedCheck_2896_;
goto v_resetjp_2876_;
}
v_resetjp_2876_:
{
lean_object* v___x_2879_; lean_object* v_size_x27_2880_; lean_object* v___x_2881_; lean_object* v_buckets_x27_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v___x_2879_ = lean_unsigned_to_nat(1u);
v_size_x27_2880_ = lean_nat_add(v_size_2859_, v___x_2879_);
lean_dec(v_size_2859_);
lean_inc(v_bkt_2874_);
v___x_2881_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2881_, 0, v_a_2857_);
lean_ctor_set(v___x_2881_, 1, v_b_2858_);
lean_ctor_set(v___x_2881_, 2, v_bkt_2874_);
v_buckets_x27_2882_ = lean_array_uset(v_buckets_2860_, v___x_2873_, v___x_2881_);
v___x_2883_ = lean_unsigned_to_nat(4u);
v___x_2884_ = lean_nat_mul(v_size_x27_2880_, v___x_2883_);
v___x_2885_ = lean_unsigned_to_nat(3u);
v___x_2886_ = lean_nat_div(v___x_2884_, v___x_2885_);
lean_dec(v___x_2884_);
v___x_2887_ = lean_array_get_size(v_buckets_x27_2882_);
v___x_2888_ = lean_nat_dec_le(v___x_2886_, v___x_2887_);
lean_dec(v___x_2886_);
if (v___x_2888_ == 0)
{
lean_object* v_val_2889_; lean_object* v___x_2891_; 
v_val_2889_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(v_buckets_x27_2882_);
if (v_isShared_2878_ == 0)
{
lean_ctor_set(v___x_2877_, 1, v_val_2889_);
lean_ctor_set(v___x_2877_, 0, v_size_x27_2880_);
v___x_2891_ = v___x_2877_;
goto v_reusejp_2890_;
}
else
{
lean_object* v_reuseFailAlloc_2892_; 
v_reuseFailAlloc_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2892_, 0, v_size_x27_2880_);
lean_ctor_set(v_reuseFailAlloc_2892_, 1, v_val_2889_);
v___x_2891_ = v_reuseFailAlloc_2892_;
goto v_reusejp_2890_;
}
v_reusejp_2890_:
{
return v___x_2891_;
}
}
else
{
lean_object* v___x_2894_; 
if (v_isShared_2878_ == 0)
{
lean_ctor_set(v___x_2877_, 1, v_buckets_x27_2882_);
lean_ctor_set(v___x_2877_, 0, v_size_x27_2880_);
v___x_2894_ = v___x_2877_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_size_x27_2880_);
lean_ctor_set(v_reuseFailAlloc_2895_, 1, v_buckets_x27_2882_);
v___x_2894_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
return v___x_2894_;
}
}
}
}
else
{
lean_dec(v_b_2858_);
lean_dec(v_a_2857_);
return v_m_2856_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(lean_object* v_m_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v_buckets_2901_; lean_object* v___x_2902_; uint64_t v___x_2903_; uint64_t v___x_2904_; uint64_t v___x_2905_; uint64_t v_fold_2906_; uint64_t v___x_2907_; uint64_t v___x_2908_; uint64_t v___x_2909_; size_t v___x_2910_; size_t v___x_2911_; size_t v___x_2912_; size_t v___x_2913_; size_t v___x_2914_; lean_object* v___x_2915_; uint8_t v___x_2916_; 
v_buckets_2901_ = lean_ctor_get(v_m_2899_, 1);
v___x_2902_ = lean_array_get_size(v_buckets_2901_);
v___x_2903_ = l_Lean_instHashableFVarId_hash(v_a_2900_);
v___x_2904_ = 32ULL;
v___x_2905_ = lean_uint64_shift_right(v___x_2903_, v___x_2904_);
v_fold_2906_ = lean_uint64_xor(v___x_2903_, v___x_2905_);
v___x_2907_ = 16ULL;
v___x_2908_ = lean_uint64_shift_right(v_fold_2906_, v___x_2907_);
v___x_2909_ = lean_uint64_xor(v_fold_2906_, v___x_2908_);
v___x_2910_ = lean_uint64_to_usize(v___x_2909_);
v___x_2911_ = lean_usize_of_nat(v___x_2902_);
v___x_2912_ = ((size_t)1ULL);
v___x_2913_ = lean_usize_sub(v___x_2911_, v___x_2912_);
v___x_2914_ = lean_usize_land(v___x_2910_, v___x_2913_);
v___x_2915_ = lean_array_uget_borrowed(v_buckets_2901_, v___x_2914_);
v___x_2916_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_2900_, v___x_2915_);
return v___x_2916_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg___boxed(lean_object* v_m_2917_, lean_object* v_a_2918_){
_start:
{
uint8_t v_res_2919_; lean_object* v_r_2920_; 
v_res_2919_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_m_2917_, v_a_2918_);
lean_dec(v_a_2918_);
lean_dec_ref(v_m_2917_);
v_r_2920_ = lean_box(v_res_2919_);
return v_r_2920_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(lean_object* v_a_2921_, lean_object* v_x_2922_){
_start:
{
if (!lean_is_scalar(v_x_2922_))
{
lean_object* v_key_2924_; lean_object* v_value_2925_; lean_object* v_tail_2926_; uint8_t v___x_2927_; 
v_key_2924_ = lean_ctor_get(v_x_2922_, 0);
v_value_2925_ = lean_ctor_get(v_x_2922_, 1);
v_tail_2926_ = lean_ctor_get(v_x_2922_, 2);
v___x_2927_ = lean_expr_eqv(v_key_2924_, v_a_2921_);
if (v___x_2927_ == 0)
{
v_x_2922_ = v_tail_2926_;
goto _start;
}
else
{
lean_object* v___x_2929_; 
lean_inc(v_value_2925_);
v___x_2929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2929_, 0, v_value_2925_);
return v___x_2929_;
}
}
else
{
lean_object* v___x_2923_; 
v___x_2923_ = lean_box(0);
return v___x_2923_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_a_2930_, lean_object* v_x_2931_){
_start:
{
lean_object* v_res_2932_; 
v_res_2932_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(v_a_2930_, v_x_2931_);
lean_dec(v_x_2931_);
lean_dec_ref(v_a_2930_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(lean_object* v_m_2933_, lean_object* v_a_2934_){
_start:
{
lean_object* v_buckets_2935_; lean_object* v___x_2936_; uint64_t v___x_2937_; uint64_t v___x_2938_; uint64_t v___x_2939_; uint64_t v_fold_2940_; uint64_t v___x_2941_; uint64_t v___x_2942_; uint64_t v___x_2943_; size_t v___x_2944_; size_t v___x_2945_; size_t v___x_2946_; size_t v___x_2947_; size_t v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; 
v_buckets_2935_ = lean_ctor_get(v_m_2933_, 1);
v___x_2936_ = lean_array_get_size(v_buckets_2935_);
v___x_2937_ = l_Lean_Expr_hash(v_a_2934_);
v___x_2938_ = 32ULL;
v___x_2939_ = lean_uint64_shift_right(v___x_2937_, v___x_2938_);
v_fold_2940_ = lean_uint64_xor(v___x_2937_, v___x_2939_);
v___x_2941_ = 16ULL;
v___x_2942_ = lean_uint64_shift_right(v_fold_2940_, v___x_2941_);
v___x_2943_ = lean_uint64_xor(v_fold_2940_, v___x_2942_);
v___x_2944_ = lean_uint64_to_usize(v___x_2943_);
v___x_2945_ = lean_usize_of_nat(v___x_2936_);
v___x_2946_ = ((size_t)1ULL);
v___x_2947_ = lean_usize_sub(v___x_2945_, v___x_2946_);
v___x_2948_ = lean_usize_land(v___x_2944_, v___x_2947_);
v___x_2949_ = lean_array_uget_borrowed(v_buckets_2935_, v___x_2948_);
v___x_2950_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(v_a_2934_, v___x_2949_);
return v___x_2950_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg___boxed(lean_object* v_m_2951_, lean_object* v_a_2952_){
_start:
{
lean_object* v_res_2953_; 
v_res_2953_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(v_m_2951_, v_a_2952_);
lean_dec_ref(v_a_2952_);
lean_dec_ref(v_m_2951_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(lean_object* v_a_2954_, lean_object* v_b_2955_, lean_object* v_x_2956_){
_start:
{
if (!lean_is_scalar(v_x_2956_))
{
lean_object* v_key_2957_; lean_object* v_value_2958_; lean_object* v_tail_2959_; lean_object* v___x_2961_; uint8_t v_isShared_2962_; uint8_t v_isSharedCheck_2971_; 
v_key_2957_ = lean_ctor_get(v_x_2956_, 0);
v_value_2958_ = lean_ctor_get(v_x_2956_, 1);
v_tail_2959_ = lean_ctor_get(v_x_2956_, 2);
v_isSharedCheck_2971_ = !lean_is_exclusive(v_x_2956_);
if (v_isSharedCheck_2971_ == 0)
{
v___x_2961_ = v_x_2956_;
v_isShared_2962_ = v_isSharedCheck_2971_;
goto v_resetjp_2960_;
}
else
{
lean_inc(v_tail_2959_);
lean_inc(v_value_2958_);
lean_inc(v_key_2957_);
lean_dec(v_x_2956_);
v___x_2961_ = lean_box(0);
v_isShared_2962_ = v_isSharedCheck_2971_;
goto v_resetjp_2960_;
}
v_resetjp_2960_:
{
uint8_t v___x_2963_; 
v___x_2963_ = lean_expr_eqv(v_key_2957_, v_a_2954_);
if (v___x_2963_ == 0)
{
lean_object* v___x_2964_; lean_object* v___x_2966_; 
v___x_2964_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(v_a_2954_, v_b_2955_, v_tail_2959_);
if (v_isShared_2962_ == 0)
{
lean_ctor_set(v___x_2961_, 2, v___x_2964_);
v___x_2966_ = v___x_2961_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2967_; 
v_reuseFailAlloc_2967_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2967_, 0, v_key_2957_);
lean_ctor_set(v_reuseFailAlloc_2967_, 1, v_value_2958_);
lean_ctor_set(v_reuseFailAlloc_2967_, 2, v___x_2964_);
v___x_2966_ = v_reuseFailAlloc_2967_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
return v___x_2966_;
}
}
else
{
lean_object* v___x_2969_; 
lean_dec(v_value_2958_);
lean_dec(v_key_2957_);
if (v_isShared_2962_ == 0)
{
lean_ctor_set(v___x_2961_, 1, v_b_2955_);
lean_ctor_set(v___x_2961_, 0, v_a_2954_);
v___x_2969_ = v___x_2961_;
goto v_reusejp_2968_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v_a_2954_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v_b_2955_);
lean_ctor_set(v_reuseFailAlloc_2970_, 2, v_tail_2959_);
v___x_2969_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2968_;
}
v_reusejp_2968_:
{
return v___x_2969_;
}
}
}
}
else
{
lean_dec(v_b_2955_);
lean_dec_ref(v_a_2954_);
return v_x_2956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(lean_object* v_x_2972_, lean_object* v_x_2973_){
_start:
{
if (!lean_is_scalar(v_x_2973_))
{
lean_object* v_key_2974_; lean_object* v_value_2975_; lean_object* v_tail_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_2999_; 
v_key_2974_ = lean_ctor_get(v_x_2973_, 0);
v_value_2975_ = lean_ctor_get(v_x_2973_, 1);
v_tail_2976_ = lean_ctor_get(v_x_2973_, 2);
v_isSharedCheck_2999_ = !lean_is_exclusive(v_x_2973_);
if (v_isSharedCheck_2999_ == 0)
{
v___x_2978_ = v_x_2973_;
v_isShared_2979_ = v_isSharedCheck_2999_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_tail_2976_);
lean_inc(v_value_2975_);
lean_inc(v_key_2974_);
lean_dec(v_x_2973_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_2999_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2980_; uint64_t v___x_2981_; uint64_t v___x_2982_; uint64_t v___x_2983_; uint64_t v_fold_2984_; uint64_t v___x_2985_; uint64_t v___x_2986_; uint64_t v___x_2987_; size_t v___x_2988_; size_t v___x_2989_; size_t v___x_2990_; size_t v___x_2991_; size_t v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
v___x_2980_ = lean_array_get_size(v_x_2972_);
v___x_2981_ = l_Lean_Expr_hash(v_key_2974_);
v___x_2982_ = 32ULL;
v___x_2983_ = lean_uint64_shift_right(v___x_2981_, v___x_2982_);
v_fold_2984_ = lean_uint64_xor(v___x_2981_, v___x_2983_);
v___x_2985_ = 16ULL;
v___x_2986_ = lean_uint64_shift_right(v_fold_2984_, v___x_2985_);
v___x_2987_ = lean_uint64_xor(v_fold_2984_, v___x_2986_);
v___x_2988_ = lean_uint64_to_usize(v___x_2987_);
v___x_2989_ = lean_usize_of_nat(v___x_2980_);
v___x_2990_ = ((size_t)1ULL);
v___x_2991_ = lean_usize_sub(v___x_2989_, v___x_2990_);
v___x_2992_ = lean_usize_land(v___x_2988_, v___x_2991_);
v___x_2993_ = lean_array_uget_borrowed(v_x_2972_, v___x_2992_);
lean_inc(v___x_2993_);
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 2, v___x_2993_);
v___x_2995_ = v___x_2978_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_key_2974_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_value_2975_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v___x_2993_);
v___x_2995_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2996_; 
v___x_2996_ = lean_array_uset(v_x_2972_, v___x_2992_, v___x_2995_);
v_x_2972_ = v___x_2996_;
v_x_2973_ = v_tail_2976_;
goto _start;
}
}
}
else
{
return v_x_2972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(lean_object* v_i_3000_, lean_object* v_source_3001_, lean_object* v_target_3002_){
_start:
{
lean_object* v___x_3003_; uint8_t v___x_3004_; 
v___x_3003_ = lean_array_get_size(v_source_3001_);
v___x_3004_ = lean_nat_dec_lt(v_i_3000_, v___x_3003_);
if (v___x_3004_ == 0)
{
lean_dec_ref(v_source_3001_);
lean_dec(v_i_3000_);
return v_target_3002_;
}
else
{
lean_object* v_xs_3005_; lean_object* v_es_3006_; lean_object* v___x_3007_; lean_object* v_source_3008_; lean_object* v_target_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; 
v_xs_3005_ = lean_ensure_exclusive_array(v_source_3001_);
v_es_3006_ = lean_array_fget_borrowed(v_xs_3005_, v_i_3000_);
v___x_3007_ = lean_box(0);
v_source_3008_ = lean_array_fset_exclusive_no_dec(v_xs_3005_, v_i_3000_, v___x_3007_);
v_target_3009_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(v_target_3002_, v_es_3006_);
v___x_3010_ = lean_unsigned_to_nat(1u);
v___x_3011_ = lean_nat_add(v_i_3000_, v___x_3010_);
lean_dec(v_i_3000_);
v_i_3000_ = v___x_3011_;
v_source_3001_ = v_source_3008_;
v_target_3002_ = v_target_3009_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(lean_object* v_data_3013_){
_start:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v_nbuckets_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3014_ = lean_array_get_size(v_data_3013_);
v___x_3015_ = lean_unsigned_to_nat(2u);
v_nbuckets_3016_ = lean_nat_mul(v___x_3014_, v___x_3015_);
v___x_3017_ = lean_unsigned_to_nat(0u);
v___x_3018_ = lean_box(0);
v___x_3019_ = lean_mk_array(v_nbuckets_3016_, v___x_3018_);
v___x_3020_ = lean_array_propagate_mark(v_data_3013_, v___x_3019_);
v___x_3021_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(v___x_3017_, v_data_3013_, v___x_3020_);
return v___x_3021_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(lean_object* v_a_3022_, lean_object* v_x_3023_){
_start:
{
if (!lean_is_scalar(v_x_3023_))
{
lean_object* v_key_3025_; lean_object* v_tail_3026_; uint8_t v___x_3027_; 
v_key_3025_ = lean_ctor_get(v_x_3023_, 0);
v_tail_3026_ = lean_ctor_get(v_x_3023_, 2);
v___x_3027_ = lean_expr_eqv(v_key_3025_, v_a_3022_);
if (v___x_3027_ == 0)
{
v_x_3023_ = v_tail_3026_;
goto _start;
}
else
{
return v___x_3027_;
}
}
else
{
uint8_t v___x_3024_; 
v___x_3024_ = 0;
return v___x_3024_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg___boxed(lean_object* v_a_3029_, lean_object* v_x_3030_){
_start:
{
uint8_t v_res_3031_; lean_object* v_r_3032_; 
v_res_3031_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(v_a_3029_, v_x_3030_);
lean_dec(v_x_3030_);
lean_dec_ref(v_a_3029_);
v_r_3032_ = lean_box(v_res_3031_);
return v_r_3032_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(lean_object* v_m_3033_, lean_object* v_a_3034_, lean_object* v_b_3035_){
_start:
{
lean_object* v_size_3036_; lean_object* v_buckets_3037_; lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3080_; 
v_size_3036_ = lean_ctor_get(v_m_3033_, 0);
v_buckets_3037_ = lean_ctor_get(v_m_3033_, 1);
v_isSharedCheck_3080_ = !lean_is_exclusive(v_m_3033_);
if (v_isSharedCheck_3080_ == 0)
{
v___x_3039_ = v_m_3033_;
v_isShared_3040_ = v_isSharedCheck_3080_;
goto v_resetjp_3038_;
}
else
{
lean_inc(v_buckets_3037_);
lean_inc(v_size_3036_);
lean_dec(v_m_3033_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3080_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
lean_object* v___x_3041_; uint64_t v___x_3042_; uint64_t v___x_3043_; uint64_t v___x_3044_; uint64_t v_fold_3045_; uint64_t v___x_3046_; uint64_t v___x_3047_; uint64_t v___x_3048_; size_t v___x_3049_; size_t v___x_3050_; size_t v___x_3051_; size_t v___x_3052_; size_t v___x_3053_; lean_object* v_bkt_3054_; uint8_t v___x_3055_; 
v___x_3041_ = lean_array_get_size(v_buckets_3037_);
v___x_3042_ = l_Lean_Expr_hash(v_a_3034_);
v___x_3043_ = 32ULL;
v___x_3044_ = lean_uint64_shift_right(v___x_3042_, v___x_3043_);
v_fold_3045_ = lean_uint64_xor(v___x_3042_, v___x_3044_);
v___x_3046_ = 16ULL;
v___x_3047_ = lean_uint64_shift_right(v_fold_3045_, v___x_3046_);
v___x_3048_ = lean_uint64_xor(v_fold_3045_, v___x_3047_);
v___x_3049_ = lean_uint64_to_usize(v___x_3048_);
v___x_3050_ = lean_usize_of_nat(v___x_3041_);
v___x_3051_ = ((size_t)1ULL);
v___x_3052_ = lean_usize_sub(v___x_3050_, v___x_3051_);
v___x_3053_ = lean_usize_land(v___x_3049_, v___x_3052_);
v_bkt_3054_ = lean_array_uget_borrowed(v_buckets_3037_, v___x_3053_);
v___x_3055_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(v_a_3034_, v_bkt_3054_);
if (v___x_3055_ == 0)
{
lean_object* v___x_3056_; lean_object* v_size_x27_3057_; lean_object* v___x_3058_; lean_object* v_buckets_x27_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; uint8_t v___x_3065_; 
v___x_3056_ = lean_unsigned_to_nat(1u);
v_size_x27_3057_ = lean_nat_add(v_size_3036_, v___x_3056_);
lean_dec(v_size_3036_);
lean_inc(v_bkt_3054_);
v___x_3058_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3058_, 0, v_a_3034_);
lean_ctor_set(v___x_3058_, 1, v_b_3035_);
lean_ctor_set(v___x_3058_, 2, v_bkt_3054_);
v_buckets_x27_3059_ = lean_array_uset(v_buckets_3037_, v___x_3053_, v___x_3058_);
v___x_3060_ = lean_unsigned_to_nat(4u);
v___x_3061_ = lean_nat_mul(v_size_x27_3057_, v___x_3060_);
v___x_3062_ = lean_unsigned_to_nat(3u);
v___x_3063_ = lean_nat_div(v___x_3061_, v___x_3062_);
lean_dec(v___x_3061_);
v___x_3064_ = lean_array_get_size(v_buckets_x27_3059_);
v___x_3065_ = lean_nat_dec_le(v___x_3063_, v___x_3064_);
lean_dec(v___x_3063_);
if (v___x_3065_ == 0)
{
lean_object* v_val_3066_; lean_object* v___x_3068_; 
v_val_3066_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(v_buckets_x27_3059_);
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v_val_3066_);
lean_ctor_set(v___x_3039_, 0, v_size_x27_3057_);
v___x_3068_ = v___x_3039_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_size_x27_3057_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v_val_3066_);
v___x_3068_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
return v___x_3068_;
}
}
else
{
lean_object* v___x_3071_; 
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v_buckets_x27_3059_);
lean_ctor_set(v___x_3039_, 0, v_size_x27_3057_);
v___x_3071_ = v___x_3039_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_size_x27_3057_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_buckets_x27_3059_);
v___x_3071_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
return v___x_3071_;
}
}
}
else
{
lean_object* v___x_3073_; lean_object* v_buckets_x27_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3078_; 
lean_inc(v_bkt_3054_);
v___x_3073_ = lean_box(0);
v_buckets_x27_3074_ = lean_array_uset(v_buckets_3037_, v___x_3053_, v___x_3073_);
v___x_3075_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(v_a_3034_, v_b_3035_, v_bkt_3054_);
v___x_3076_ = lean_array_uset(v_buckets_x27_3074_, v___x_3053_, v___x_3075_);
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v___x_3076_);
v___x_3078_ = v___x_3039_;
goto v_reusejp_3077_;
}
else
{
lean_object* v_reuseFailAlloc_3079_; 
v_reuseFailAlloc_3079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3079_, 0, v_size_3036_);
lean_ctor_set(v_reuseFailAlloc_3079_, 1, v___x_3076_);
v___x_3078_ = v_reuseFailAlloc_3079_;
goto v_reusejp_3077_;
}
v_reusejp_3077_:
{
return v___x_3078_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(lean_object* v_g_3081_, lean_object* v_e_3082_, lean_object* v_a_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_){
_start:
{
lean_object* v_a_3089_; lean_object* v_fst_3090_; lean_object* v___y_3096_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3099_ = lean_st_ref_get(v_a_3083_);
v___x_3100_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(v___x_3099_, v_e_3082_);
lean_dec(v___x_3099_);
if (!lean_is_scalar(v___x_3100_))
{
lean_object* v_val_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3166_; 
lean_dec_ref(v_e_3082_);
lean_dec_ref(v_g_3081_);
v_val_3158_ = lean_ctor_get(v___x_3100_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v___x_3100_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3160_ = v___x_3100_;
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_val_3158_);
lean_dec(v___x_3100_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v___x_3162_; lean_object* v___x_3164_; 
v___x_3162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3162_, 0, v_val_3158_);
lean_ctor_set(v___x_3162_, 1, v___y_3084_);
if (v_isShared_3161_ == 0)
{
lean_ctor_set_tag(v___x_3160_, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3162_);
v___x_3164_ = v___x_3160_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v___x_3162_);
v___x_3164_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
return v___x_3164_;
}
}
}
else
{
lean_object* v___x_3101_; 
lean_inc_ref(v_g_3081_);
lean_inc(v___y_3086_);
lean_inc_ref(v___y_3085_);
lean_inc_ref(v_e_3082_);
v___x_3101_ = lean_apply_5(v_g_3081_, v_e_3082_, v___y_3084_, v___y_3085_, v___y_3086_, lean_box(0));
if (lean_ptr_tag(v___x_3101_) == 0)
{
lean_object* v_a_3102_; lean_object* v_fst_3103_; lean_object* v_snd_3104_; lean_object* v___x_3106_; uint8_t v_isShared_3107_; uint8_t v_isSharedCheck_3149_; 
v_a_3102_ = lean_ctor_get(v___x_3101_, 0);
lean_inc(v_a_3102_);
lean_dec_ref_known(v___x_3101_, 1);
v_fst_3103_ = lean_ctor_get(v_a_3102_, 0);
v_snd_3104_ = lean_ctor_get(v_a_3102_, 1);
v_isSharedCheck_3149_ = !lean_is_exclusive(v_a_3102_);
if (v_isSharedCheck_3149_ == 0)
{
v___x_3106_ = v_a_3102_;
v_isShared_3107_ = v_isSharedCheck_3149_;
goto v_resetjp_3105_;
}
else
{
lean_inc(v_snd_3104_);
lean_inc(v_fst_3103_);
lean_dec(v_a_3102_);
v___x_3106_ = lean_box(0);
v_isShared_3107_ = v_isSharedCheck_3149_;
goto v_resetjp_3105_;
}
v_resetjp_3105_:
{
lean_object* v_d_3109_; lean_object* v_b_3110_; lean_object* v___y_3111_; uint8_t v___x_3116_; 
v___x_3116_ = lean_unbox(v_fst_3103_);
lean_dec(v_fst_3103_);
if (v___x_3116_ == 0)
{
lean_object* v___x_3117_; lean_object* v___x_3119_; 
lean_dec_ref(v_g_3081_);
v___x_3117_ = lean_box(0);
if (v_isShared_3107_ == 0)
{
lean_ctor_set(v___x_3106_, 0, v___x_3117_);
v___x_3119_ = v___x_3106_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v___x_3117_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v_snd_3104_);
v___x_3119_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
v_a_3089_ = v___x_3119_;
v_fst_3090_ = v___x_3117_;
goto v___jp_3088_;
}
}
else
{
switch(lean_ptr_tag(v_e_3082_))
{
case 7:
{
lean_object* v_binderType_3121_; lean_object* v_body_3122_; 
lean_del_object(v___x_3106_);
v_binderType_3121_ = lean_ctor_get(v_e_3082_, 1);
v_body_3122_ = lean_ctor_get(v_e_3082_, 2);
lean_inc_ref(v_body_3122_);
lean_inc_ref(v_binderType_3121_);
v_d_3109_ = v_binderType_3121_;
v_b_3110_ = v_body_3122_;
v___y_3111_ = v_a_3083_;
goto v___jp_3108_;
}
case 6:
{
lean_object* v_binderType_3123_; lean_object* v_body_3124_; 
lean_del_object(v___x_3106_);
v_binderType_3123_ = lean_ctor_get(v_e_3082_, 1);
v_body_3124_ = lean_ctor_get(v_e_3082_, 2);
lean_inc_ref(v_body_3124_);
lean_inc_ref(v_binderType_3123_);
v_d_3109_ = v_binderType_3123_;
v_b_3110_ = v_body_3124_;
v___y_3111_ = v_a_3083_;
goto v___jp_3108_;
}
case 8:
{
lean_object* v_type_3125_; lean_object* v_value_3126_; lean_object* v_body_3127_; lean_object* v___x_3128_; 
lean_del_object(v___x_3106_);
v_type_3125_ = lean_ctor_get(v_e_3082_, 1);
v_value_3126_ = lean_ctor_get(v_e_3082_, 2);
v_body_3127_ = lean_ctor_get(v_e_3082_, 3);
lean_inc_ref(v_type_3125_);
lean_inc_ref(v_g_3081_);
v___x_3128_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_type_3125_, v_a_3083_, v_snd_3104_, v___y_3085_, v___y_3086_);
if (lean_ptr_tag(v___x_3128_) == 0)
{
lean_object* v_a_3129_; lean_object* v_snd_3130_; lean_object* v___x_3131_; 
v_a_3129_ = lean_ctor_get(v___x_3128_, 0);
lean_inc(v_a_3129_);
lean_dec_ref_known(v___x_3128_, 1);
v_snd_3130_ = lean_ctor_get(v_a_3129_, 1);
lean_inc(v_snd_3130_);
lean_dec(v_a_3129_);
lean_inc_ref(v_value_3126_);
lean_inc_ref(v_g_3081_);
v___x_3131_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_value_3126_, v_a_3083_, v_snd_3130_, v___y_3085_, v___y_3086_);
if (lean_ptr_tag(v___x_3131_) == 0)
{
lean_object* v_a_3132_; lean_object* v_snd_3133_; lean_object* v___x_3134_; 
v_a_3132_ = lean_ctor_get(v___x_3131_, 0);
lean_inc(v_a_3132_);
lean_dec_ref_known(v___x_3131_, 1);
v_snd_3133_ = lean_ctor_get(v_a_3132_, 1);
lean_inc(v_snd_3133_);
lean_dec(v_a_3132_);
lean_inc_ref(v_body_3127_);
v___x_3134_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_body_3127_, v_a_3083_, v_snd_3133_, v___y_3085_, v___y_3086_);
v___y_3096_ = v___x_3134_;
goto v___jp_3095_;
}
else
{
lean_dec_ref_known(v_e_3082_, 4);
lean_dec_ref(v_g_3081_);
return v___x_3131_;
}
}
else
{
lean_dec_ref_known(v_e_3082_, 4);
lean_dec_ref(v_g_3081_);
return v___x_3128_;
}
}
case 5:
{
lean_object* v_fn_3135_; lean_object* v_arg_3136_; lean_object* v___x_3137_; 
lean_del_object(v___x_3106_);
v_fn_3135_ = lean_ctor_get(v_e_3082_, 0);
v_arg_3136_ = lean_ctor_get(v_e_3082_, 1);
lean_inc_ref(v_fn_3135_);
lean_inc_ref(v_g_3081_);
v___x_3137_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_fn_3135_, v_a_3083_, v_snd_3104_, v___y_3085_, v___y_3086_);
if (lean_ptr_tag(v___x_3137_) == 0)
{
lean_object* v_a_3138_; lean_object* v_snd_3139_; lean_object* v___x_3140_; 
v_a_3138_ = lean_ctor_get(v___x_3137_, 0);
lean_inc(v_a_3138_);
lean_dec_ref_known(v___x_3137_, 1);
v_snd_3139_ = lean_ctor_get(v_a_3138_, 1);
lean_inc(v_snd_3139_);
lean_dec(v_a_3138_);
lean_inc_ref(v_arg_3136_);
v___x_3140_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_arg_3136_, v_a_3083_, v_snd_3139_, v___y_3085_, v___y_3086_);
v___y_3096_ = v___x_3140_;
goto v___jp_3095_;
}
else
{
lean_dec_ref_known(v_e_3082_, 2);
lean_dec_ref(v_g_3081_);
return v___x_3137_;
}
}
case 10:
{
lean_object* v_expr_3141_; lean_object* v___x_3142_; 
lean_del_object(v___x_3106_);
v_expr_3141_ = lean_ctor_get(v_e_3082_, 1);
lean_inc_ref(v_expr_3141_);
v___x_3142_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_expr_3141_, v_a_3083_, v_snd_3104_, v___y_3085_, v___y_3086_);
v___y_3096_ = v___x_3142_;
goto v___jp_3095_;
}
case 11:
{
lean_object* v_struct_3143_; lean_object* v___x_3144_; 
lean_del_object(v___x_3106_);
v_struct_3143_ = lean_ctor_get(v_e_3082_, 2);
lean_inc_ref(v_struct_3143_);
v___x_3144_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_struct_3143_, v_a_3083_, v_snd_3104_, v___y_3085_, v___y_3086_);
v___y_3096_ = v___x_3144_;
goto v___jp_3095_;
}
default: 
{
lean_object* v___x_3145_; lean_object* v___x_3147_; 
lean_dec_ref(v_g_3081_);
v___x_3145_ = lean_box(0);
if (v_isShared_3107_ == 0)
{
lean_ctor_set(v___x_3106_, 0, v___x_3145_);
v___x_3147_ = v___x_3106_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v___x_3145_);
lean_ctor_set(v_reuseFailAlloc_3148_, 1, v_snd_3104_);
v___x_3147_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
v_a_3089_ = v___x_3147_;
v_fst_3090_ = v___x_3145_;
goto v___jp_3088_;
}
}
}
}
v___jp_3108_:
{
lean_object* v___x_3112_; 
lean_inc_ref(v_g_3081_);
v___x_3112_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_d_3109_, v___y_3111_, v_snd_3104_, v___y_3085_, v___y_3086_);
if (lean_ptr_tag(v___x_3112_) == 0)
{
lean_object* v_a_3113_; lean_object* v_snd_3114_; lean_object* v___x_3115_; 
v_a_3113_ = lean_ctor_get(v___x_3112_, 0);
lean_inc(v_a_3113_);
lean_dec_ref_known(v___x_3112_, 1);
v_snd_3114_ = lean_ctor_get(v_a_3113_, 1);
lean_inc(v_snd_3114_);
lean_dec(v_a_3113_);
v___x_3115_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3081_, v_b_3110_, v___y_3111_, v_snd_3114_, v___y_3085_, v___y_3086_);
v___y_3096_ = v___x_3115_;
goto v___jp_3095_;
}
else
{
lean_dec_ref(v_b_3110_);
lean_dec_ref(v_e_3082_);
lean_dec_ref(v_g_3081_);
return v___x_3112_;
}
}
}
}
else
{
lean_object* v_a_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3157_; 
lean_dec_ref(v_e_3082_);
lean_dec_ref(v_g_3081_);
v_a_3150_ = lean_ctor_get(v___x_3101_, 0);
v_isSharedCheck_3157_ = !lean_is_exclusive(v___x_3101_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3152_ = v___x_3101_;
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_a_3150_);
lean_dec(v___x_3101_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3155_; 
if (v_isShared_3153_ == 0)
{
v___x_3155_ = v___x_3152_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_a_3150_);
v___x_3155_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
return v___x_3155_;
}
}
}
}
v___jp_3088_:
{
lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3091_ = lean_st_ref_take(v_a_3083_);
v___x_3092_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(v___x_3091_, v_e_3082_, v_fst_3090_);
v___x_3093_ = lean_st_ref_put(v_a_3083_, v___x_3092_);
v___x_3094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3094_, 0, v_a_3089_);
return v___x_3094_;
}
v___jp_3095_:
{
if (lean_ptr_tag(v___y_3096_) == 0)
{
lean_object* v_a_3097_; lean_object* v_fst_3098_; 
v_a_3097_ = lean_ctor_get(v___y_3096_, 0);
lean_inc(v_a_3097_);
lean_dec_ref_known(v___y_3096_, 1);
v_fst_3098_ = lean_ctor_get(v_a_3097_, 0);
lean_inc(v_fst_3098_);
v_a_3089_ = v_a_3097_;
v_fst_3090_ = v_fst_3098_;
goto v___jp_3088_;
}
else
{
lean_dec_ref(v_e_3082_);
return v___y_3096_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3___boxed(lean_object* v_g_3167_, lean_object* v_e_3168_, lean_object* v_a_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v_g_3167_, v_e_3168_, v_a_3169_, v___y_3170_, v___y_3171_, v___y_3172_);
lean_dec(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec(v_a_3169_);
return v_res_3174_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0(void){
_start:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; 
v___x_3175_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Closure_mkValueTypeClosureAux_spec__1___redArg___closed__0);
v___x_3176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3176_, 0, v___x_3175_);
return v___x_3176_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1(void){
_start:
{
lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; 
v___x_3177_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0);
v___x_3178_ = lean_unsigned_to_nat(0u);
v___x_3179_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3179_, 0, v___x_3178_);
lean_ctor_set(v___x_3179_, 1, v___x_3178_);
lean_ctor_set(v___x_3179_, 2, v___x_3178_);
lean_ctor_set(v___x_3179_, 3, v___x_3178_);
lean_ctor_set(v___x_3179_, 4, v___x_3177_);
lean_ctor_set(v___x_3179_, 5, v___x_3177_);
lean_ctor_set(v___x_3179_, 6, v___x_3177_);
lean_ctor_set(v___x_3179_, 7, v___x_3177_);
lean_ctor_set(v___x_3179_, 8, v___x_3177_);
lean_ctor_set(v___x_3179_, 9, v___x_3177_);
lean_ctor_set(v___x_3179_, 10, v___x_3177_);
return v___x_3179_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2(void){
_start:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; 
v___x_3180_ = lean_unsigned_to_nat(32u);
v___x_3181_ = lean_mk_empty_array_with_capacity(v___x_3180_);
v___x_3182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3182_, 0, v___x_3181_);
return v___x_3182_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3(void){
_start:
{
size_t v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3183_ = ((size_t)5ULL);
v___x_3184_ = lean_unsigned_to_nat(0u);
v___x_3185_ = lean_unsigned_to_nat(32u);
v___x_3186_ = lean_mk_empty_array_with_capacity(v___x_3185_);
v___x_3187_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__2);
v___x_3188_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3188_, 0, v___x_3187_);
lean_ctor_set(v___x_3188_, 1, v___x_3186_);
lean_ctor_set(v___x_3188_, 2, v___x_3184_);
lean_ctor_set(v___x_3188_, 3, v___x_3184_);
lean_ctor_set_usize(v___x_3188_, 4, v___x_3183_);
return v___x_3188_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4(void){
_start:
{
lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; 
v___x_3189_ = lean_box(1);
v___x_3190_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__3);
v___x_3191_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__0);
v___x_3192_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3191_);
lean_ctor_set(v___x_3192_, 1, v___x_3190_);
lean_ctor_set(v___x_3192_, 2, v___x_3189_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(lean_object* v_msgData_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_){
_start:
{
lean_object* v___x_3197_; lean_object* v_toCold_3198_; lean_object* v_env_3199_; lean_object* v_options_3200_; uint8_t v___x_3201_; lean_object* v_env_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; 
v___x_3197_ = lean_st_ref_get(v___y_3195_);
v_toCold_3198_ = lean_ctor_get(v___y_3194_, 0);
v_env_3199_ = lean_ctor_get(v___x_3197_, 0);
lean_inc_ref(v_env_3199_);
lean_dec(v___x_3197_);
v_options_3200_ = lean_ctor_get(v_toCold_3198_, 2);
v___x_3201_ = 0;
v_env_3202_ = l_Lean_Environment_setRecordingDeps(v_env_3199_, v___x_3201_);
v___x_3203_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__1);
v___x_3204_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___closed__4);
lean_inc_ref(v_options_3200_);
v___x_3205_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3205_, 0, v_env_3202_);
lean_ctor_set(v___x_3205_, 1, v___x_3203_);
lean_ctor_set(v___x_3205_, 2, v___x_3204_);
lean_ctor_set(v___x_3205_, 3, v_options_3200_);
v___x_3206_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3206_, 0, v___x_3205_);
lean_ctor_set(v___x_3206_, 1, v_msgData_3193_);
v___x_3207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3207_, 0, v___x_3206_);
return v___x_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10___boxed(lean_object* v_msgData_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msgData_3208_, v___y_3209_, v___y_3210_);
lean_dec(v___y_3210_);
lean_dec_ref(v___y_3209_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(lean_object* v_msg_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v_ref_3217_; lean_object* v___x_3218_; lean_object* v_a_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3227_; 
v_ref_3217_ = lean_ctor_get(v___y_3214_, 2);
v___x_3218_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msg_3213_, v___y_3214_, v___y_3215_);
v_a_3219_ = lean_ctor_get(v___x_3218_, 0);
v_isSharedCheck_3227_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3227_ == 0)
{
v___x_3221_ = v___x_3218_;
v_isShared_3222_ = v_isSharedCheck_3227_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_a_3219_);
lean_dec(v___x_3218_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3227_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v___x_3223_; lean_object* v___x_3225_; 
lean_inc(v_ref_3217_);
v___x_3223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3223_, 0, v_ref_3217_);
lean_ctor_set(v___x_3223_, 1, v_a_3219_);
if (v_isShared_3222_ == 0)
{
lean_ctor_set_tag(v___x_3221_, 1);
lean_ctor_set(v___x_3221_, 0, v___x_3223_);
v___x_3225_ = v___x_3221_;
goto v_reusejp_3224_;
}
else
{
lean_object* v_reuseFailAlloc_3226_; 
v_reuseFailAlloc_3226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3226_, 0, v___x_3223_);
v___x_3225_ = v_reuseFailAlloc_3226_;
goto v_reusejp_3224_;
}
v_reusejp_3224_:
{
return v___x_3225_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg___boxed(lean_object* v_msg_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_){
_start:
{
lean_object* v_res_3232_; 
v_res_3232_ = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(v_msg_3228_, v___y_3229_, v___y_3230_);
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
return v_res_3232_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(lean_object* v_cls_3236_, lean_object* v_msg_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_){
_start:
{
lean_object* v_ref_3242_; lean_object* v___x_3243_; lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3290_; 
v_ref_3242_ = lean_ctor_get(v___y_3239_, 2);
v___x_3243_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msg_3237_, v___y_3239_, v___y_3240_);
v_a_3244_ = lean_ctor_get(v___x_3243_, 0);
v_isSharedCheck_3290_ = !lean_is_exclusive(v___x_3243_);
if (v_isSharedCheck_3290_ == 0)
{
v___x_3246_ = v___x_3243_;
v_isShared_3247_ = v_isSharedCheck_3290_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v___x_3243_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3290_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3248_; lean_object* v_traceState_3249_; lean_object* v_env_3250_; lean_object* v_nextMacroScope_3251_; lean_object* v_ngen_3252_; lean_object* v_auxDeclNGen_3253_; lean_object* v_cache_3254_; lean_object* v_recordedDeps_3255_; lean_object* v_messages_3256_; lean_object* v_infoState_3257_; lean_object* v_snapshotTasks_3258_; lean_object* v___x_3260_; uint8_t v_isShared_3261_; uint8_t v_isSharedCheck_3289_; 
v___x_3248_ = lean_st_ref_take(v___y_3240_);
v_traceState_3249_ = lean_ctor_get(v___x_3248_, 4);
v_env_3250_ = lean_ctor_get(v___x_3248_, 0);
v_nextMacroScope_3251_ = lean_ctor_get(v___x_3248_, 1);
v_ngen_3252_ = lean_ctor_get(v___x_3248_, 2);
v_auxDeclNGen_3253_ = lean_ctor_get(v___x_3248_, 3);
v_cache_3254_ = lean_ctor_get(v___x_3248_, 5);
v_recordedDeps_3255_ = lean_ctor_get(v___x_3248_, 6);
v_messages_3256_ = lean_ctor_get(v___x_3248_, 7);
v_infoState_3257_ = lean_ctor_get(v___x_3248_, 8);
v_snapshotTasks_3258_ = lean_ctor_get(v___x_3248_, 9);
v_isSharedCheck_3289_ = !lean_is_exclusive(v___x_3248_);
if (v_isSharedCheck_3289_ == 0)
{
v___x_3260_ = v___x_3248_;
v_isShared_3261_ = v_isSharedCheck_3289_;
goto v_resetjp_3259_;
}
else
{
lean_inc(v_snapshotTasks_3258_);
lean_inc(v_infoState_3257_);
lean_inc(v_messages_3256_);
lean_inc(v_recordedDeps_3255_);
lean_inc(v_cache_3254_);
lean_inc(v_traceState_3249_);
lean_inc(v_auxDeclNGen_3253_);
lean_inc(v_ngen_3252_);
lean_inc(v_nextMacroScope_3251_);
lean_inc(v_env_3250_);
lean_dec(v___x_3248_);
v___x_3260_ = lean_box(0);
v_isShared_3261_ = v_isSharedCheck_3289_;
goto v_resetjp_3259_;
}
v_resetjp_3259_:
{
uint64_t v_tid_3262_; lean_object* v_traces_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3288_; 
v_tid_3262_ = lean_ctor_get_uint64(v_traceState_3249_, sizeof(void*)*1);
v_traces_3263_ = lean_ctor_get(v_traceState_3249_, 0);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_traceState_3249_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3265_ = v_traceState_3249_;
v_isShared_3266_ = v_isSharedCheck_3288_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_traces_3263_);
lean_dec(v_traceState_3249_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3288_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; double v___x_3269_; uint8_t v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3278_; 
v___x_3267_ = lean_box(0);
v___x_3268_ = lean_box(0);
v___x_3269_ = lean_float_of_bits(0ULL);
v___x_3270_ = 0;
v___x_3271_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0));
v___x_3272_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3272_, 0, v_cls_3236_);
lean_ctor_set(v___x_3272_, 1, v___x_3268_);
lean_ctor_set(v___x_3272_, 2, v___x_3271_);
lean_ctor_set_float(v___x_3272_, sizeof(void*)*3, v___x_3269_);
lean_ctor_set_float(v___x_3272_, sizeof(void*)*3 + 8, v___x_3269_);
lean_ctor_set_uint8(v___x_3272_, sizeof(void*)*3 + 16, v___x_3270_);
v___x_3273_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1));
v___x_3274_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3274_, 0, v___x_3272_);
lean_ctor_set(v___x_3274_, 1, v_a_3244_);
lean_ctor_set(v___x_3274_, 2, v___x_3273_);
lean_inc(v_ref_3242_);
v___x_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3275_, 0, v_ref_3242_);
lean_ctor_set(v___x_3275_, 1, v___x_3274_);
v___x_3276_ = l_Lean_PersistentArray_push___redArg(v_traces_3263_, v___x_3275_);
if (v_isShared_3266_ == 0)
{
lean_ctor_set(v___x_3265_, 0, v___x_3276_);
v___x_3278_ = v___x_3265_;
goto v_reusejp_3277_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v___x_3276_);
lean_ctor_set_uint64(v_reuseFailAlloc_3287_, sizeof(void*)*1, v_tid_3262_);
v___x_3278_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3277_;
}
v_reusejp_3277_:
{
lean_object* v___x_3280_; 
if (v_isShared_3261_ == 0)
{
lean_ctor_set(v___x_3260_, 4, v___x_3278_);
v___x_3280_ = v___x_3260_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v_env_3250_);
lean_ctor_set(v_reuseFailAlloc_3286_, 1, v_nextMacroScope_3251_);
lean_ctor_set(v_reuseFailAlloc_3286_, 2, v_ngen_3252_);
lean_ctor_set(v_reuseFailAlloc_3286_, 3, v_auxDeclNGen_3253_);
lean_ctor_set(v_reuseFailAlloc_3286_, 4, v___x_3278_);
lean_ctor_set(v_reuseFailAlloc_3286_, 5, v_cache_3254_);
lean_ctor_set(v_reuseFailAlloc_3286_, 6, v_recordedDeps_3255_);
lean_ctor_set(v_reuseFailAlloc_3286_, 7, v_messages_3256_);
lean_ctor_set(v_reuseFailAlloc_3286_, 8, v_infoState_3257_);
lean_ctor_set(v_reuseFailAlloc_3286_, 9, v_snapshotTasks_3258_);
v___x_3280_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3284_; 
v___x_3281_ = lean_st_ref_put(v___y_3240_, v___x_3280_);
v___x_3282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3282_, 0, v___x_3267_);
lean_ctor_set(v___x_3282_, 1, v___y_3238_);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v___x_3282_);
v___x_3284_ = v___x_3246_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v___x_3282_);
v___x_3284_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
return v___x_3284_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___boxed(lean_object* v_cls_3291_, lean_object* v_msg_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
lean_object* v_res_3297_; 
v_res_3297_ = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(v_cls_3291_, v_msg_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(lean_object* v_a_3298_, lean_object* v_x_3299_){
_start:
{
if (!lean_is_scalar(v_x_3299_))
{
lean_object* v_key_3301_; lean_object* v_value_3302_; lean_object* v_tail_3303_; uint8_t v___x_3304_; 
v_key_3301_ = lean_ctor_get(v_x_3299_, 0);
v_value_3302_ = lean_ctor_get(v_x_3299_, 1);
v_tail_3303_ = lean_ctor_get(v_x_3299_, 2);
v___x_3304_ = l_Lean_instBEqFVarId_beq(v_key_3301_, v_a_3298_);
if (v___x_3304_ == 0)
{
v_x_3299_ = v_tail_3303_;
goto _start;
}
else
{
lean_object* v___x_3306_; 
lean_inc(v_value_3302_);
v___x_3306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3306_, 0, v_value_3302_);
return v___x_3306_;
}
}
else
{
lean_object* v___x_3300_; 
v___x_3300_ = lean_box(0);
return v___x_3300_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_3307_, lean_object* v_x_3308_){
_start:
{
lean_object* v_res_3309_; 
v_res_3309_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(v_a_3307_, v_x_3308_);
lean_dec(v_x_3308_);
lean_dec(v_a_3307_);
return v_res_3309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(lean_object* v_m_3310_, lean_object* v_a_3311_){
_start:
{
lean_object* v_buckets_3312_; lean_object* v___x_3313_; uint64_t v___x_3314_; uint64_t v___x_3315_; uint64_t v___x_3316_; uint64_t v_fold_3317_; uint64_t v___x_3318_; uint64_t v___x_3319_; uint64_t v___x_3320_; size_t v___x_3321_; size_t v___x_3322_; size_t v___x_3323_; size_t v___x_3324_; size_t v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v_buckets_3312_ = lean_ctor_get(v_m_3310_, 1);
v___x_3313_ = lean_array_get_size(v_buckets_3312_);
v___x_3314_ = l_Lean_instHashableFVarId_hash(v_a_3311_);
v___x_3315_ = 32ULL;
v___x_3316_ = lean_uint64_shift_right(v___x_3314_, v___x_3315_);
v_fold_3317_ = lean_uint64_xor(v___x_3314_, v___x_3316_);
v___x_3318_ = 16ULL;
v___x_3319_ = lean_uint64_shift_right(v_fold_3317_, v___x_3318_);
v___x_3320_ = lean_uint64_xor(v_fold_3317_, v___x_3319_);
v___x_3321_ = lean_uint64_to_usize(v___x_3320_);
v___x_3322_ = lean_usize_of_nat(v___x_3313_);
v___x_3323_ = ((size_t)1ULL);
v___x_3324_ = lean_usize_sub(v___x_3322_, v___x_3323_);
v___x_3325_ = lean_usize_land(v___x_3321_, v___x_3324_);
v___x_3326_ = lean_array_uget_borrowed(v_buckets_3312_, v___x_3325_);
v___x_3327_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(v_a_3311_, v___x_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg___boxed(lean_object* v_m_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(v_m_3328_, v_a_3329_);
lean_dec(v_a_3329_);
lean_dec_ref(v_m_3328_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0___boxed(lean_object* v___x_3331_, lean_object* v_m_3332_, lean_object* v_e_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_){
_start:
{
uint8_t v___x_13488__boxed_3338_; lean_object* v_res_3339_; 
v___x_13488__boxed_3338_ = lean_unbox(v___x_3331_);
v_res_3339_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0(v___x_13488__boxed_3338_, v_m_3332_, v_e_3333_, v___y_3334_, v___y_3335_, v___y_3336_);
lean_dec(v___y_3336_);
lean_dec_ref(v___y_3335_);
lean_dec_ref(v_e_3333_);
return v_res_3339_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0(void){
_start:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3340_ = lean_box(0);
v___x_3341_ = lean_unsigned_to_nat(16u);
v___x_3342_ = lean_mk_array(v___x_3341_, v___x_3340_);
return v___x_3342_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1(void){
_start:
{
lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; 
v___x_3343_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__0);
v___x_3344_ = lean_unsigned_to_nat(0u);
v___x_3345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3345_, 0, v___x_3344_);
lean_ctor_set(v___x_3345_, 1, v___x_3343_);
return v___x_3345_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5(void){
_start:
{
lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3349_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__4));
v___x_3350_ = lean_unsigned_to_nat(4u);
v___x_3351_ = lean_unsigned_to_nat(390u);
v___x_3352_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__3));
v___x_3353_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3354_ = l_mkPanicMessageWithDecl(v___x_3353_, v___x_3352_, v___x_3351_, v___x_3350_, v___x_3349_);
return v___x_3354_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7(void){
_start:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; 
v___x_3356_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__6));
v___x_3357_ = l_Lean_stringToMessageData(v___x_3356_);
return v___x_3357_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13(void){
_start:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; 
v___x_3366_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
v___x_3367_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12));
v___x_3368_ = l_Lean_Name_append(v___x_3367_, v___x_3366_);
return v___x_3368_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15(void){
_start:
{
lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3370_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__14));
v___x_3371_ = l_Lean_stringToMessageData(v___x_3370_);
return v___x_3371_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17(void){
_start:
{
lean_object* v___x_3373_; lean_object* v___x_3374_; 
v___x_3373_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__16));
v___x_3374_ = l_Lean_stringToMessageData(v___x_3373_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(lean_object* v_m_3375_, lean_object* v_fvarId_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(v_m_3375_, v_fvarId_3376_);
if (lean_obj_tag(v___x_3381_) == 1)
{
lean_object* v_val_3382_; lean_object* v___x_3384_; uint8_t v_isShared_3385_; uint8_t v_isSharedCheck_3492_; 
v_val_3382_ = lean_ctor_get(v___x_3381_, 0);
v_isSharedCheck_3492_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3492_ == 0)
{
v___x_3384_ = v___x_3381_;
v_isShared_3385_ = v_isSharedCheck_3492_;
goto v_resetjp_3383_;
}
else
{
lean_inc(v_val_3382_);
lean_dec(v___x_3381_);
v___x_3384_ = lean_box(0);
v_isShared_3385_ = v_isSharedCheck_3492_;
goto v_resetjp_3383_;
}
v_resetjp_3383_:
{
lean_object* v_fst_3386_; lean_object* v_snd_3387_; lean_object* v___x_3389_; uint8_t v_isShared_3390_; uint8_t v_isSharedCheck_3491_; 
v_fst_3386_ = lean_ctor_get(v_val_3382_, 0);
v_snd_3387_ = lean_ctor_get(v_val_3382_, 1);
v_isSharedCheck_3491_ = !lean_is_exclusive(v_val_3382_);
if (v_isSharedCheck_3491_ == 0)
{
v___x_3389_ = v_val_3382_;
v_isShared_3390_ = v_isSharedCheck_3491_;
goto v_resetjp_3388_;
}
else
{
lean_inc(v_snd_3387_);
lean_inc(v_fst_3386_);
lean_dec(v_val_3382_);
v___x_3389_ = lean_box(0);
v_isShared_3390_ = v_isSharedCheck_3491_;
goto v_resetjp_3388_;
}
v_resetjp_3388_:
{
lean_object* v_tempMark_3391_; lean_object* v_doneMark_3392_; lean_object* v___x_3393_; uint8_t v___x_3394_; 
v_tempMark_3391_ = lean_ctor_get(v_a_3377_, 0);
v_doneMark_3392_ = lean_ctor_get(v_a_3377_, 1);
v___x_3393_ = l_Lean_LocalDecl_fvarId(v_fst_3386_);
v___x_3394_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_doneMark_3392_, v___x_3393_);
if (v___x_3394_ == 0)
{
lean_object* v_toCold_3395_; lean_object* v_options_3396_; lean_object* v_inheritedTraceOptions_3397_; uint8_t v_hasTrace_3398_; uint8_t v___x_3399_; lean_object* v___x_3400_; lean_object* v___f_3401_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v___y_3405_; lean_object* v___y_3459_; lean_object* v_tempMark_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; 
lean_del_object(v___x_3389_);
lean_del_object(v___x_3384_);
v_toCold_3395_ = lean_ctor_get(v_a_3378_, 0);
v_options_3396_ = lean_ctor_get(v_toCold_3395_, 2);
v_inheritedTraceOptions_3397_ = lean_ctor_get(v_toCold_3395_, 11);
v_hasTrace_3398_ = lean_ctor_get_uint8(v_options_3396_, sizeof(void*)*1);
v___x_3399_ = 1;
v___x_3400_ = lean_box(v___x_3399_);
v___f_3401_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3401_, 0, v___x_3400_);
lean_closure_set(v___f_3401_, 1, v_m_3375_);
if (v_hasTrace_3398_ == 0)
{
lean_inc_ref(v_tempMark_3391_);
v___y_3459_ = v_a_3377_;
v_tempMark_3460_ = v_tempMark_3391_;
v___y_3461_ = v_a_3378_;
v___y_3462_ = v_a_3379_;
goto v___jp_3458_;
}
else
{
lean_object* v___x_3468_; lean_object* v___x_3469_; uint8_t v___x_3470_; 
v___x_3468_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
v___x_3469_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13);
v___x_3470_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3397_, v_options_3396_, v___x_3469_);
if (v___x_3470_ == 0)
{
lean_inc_ref(v_tempMark_3391_);
v___y_3459_ = v_a_3377_;
v_tempMark_3460_ = v_tempMark_3391_;
v___y_3461_ = v_a_3378_;
v___y_3462_ = v_a_3379_;
goto v___jp_3458_;
}
else
{
lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3471_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__15);
lean_inc(v___x_3393_);
v___x_3472_ = l_Lean_mkFVar(v___x_3393_);
v___x_3473_ = l_Lean_MessageData_ofExpr(v___x_3472_);
v___x_3474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3474_, 0, v___x_3471_);
lean_ctor_set(v___x_3474_, 1, v___x_3473_);
v___x_3475_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__17);
v___x_3476_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3476_, 0, v___x_3474_);
lean_ctor_set(v___x_3476_, 1, v___x_3475_);
v___x_3477_ = l_Lean_LocalDecl_type(v_fst_3386_);
v___x_3478_ = l_Lean_MessageData_ofExpr(v___x_3477_);
v___x_3479_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3479_, 0, v___x_3476_);
lean_ctor_set(v___x_3479_, 1, v___x_3478_);
v___x_3480_ = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(v___x_3468_, v___x_3479_, v_a_3377_, v_a_3378_, v_a_3379_);
if (lean_ptr_tag(v___x_3480_) == 0)
{
lean_object* v_a_3481_; lean_object* v_snd_3482_; lean_object* v_tempMark_3483_; 
v_a_3481_ = lean_ctor_get(v___x_3480_, 0);
lean_inc(v_a_3481_);
lean_dec_ref_known(v___x_3480_, 1);
v_snd_3482_ = lean_ctor_get(v_a_3481_, 1);
lean_inc(v_snd_3482_);
lean_dec(v_a_3481_);
v_tempMark_3483_ = lean_ctor_get(v_snd_3482_, 0);
lean_inc_ref(v_tempMark_3483_);
v___y_3459_ = v_snd_3482_;
v_tempMark_3460_ = v_tempMark_3483_;
v___y_3461_ = v_a_3378_;
v___y_3462_ = v_a_3379_;
goto v___jp_3458_;
}
else
{
lean_dec_ref(v___f_3401_);
lean_dec(v___x_3393_);
lean_dec(v_snd_3387_);
lean_dec(v_fst_3386_);
return v___x_3480_;
}
}
}
v___jp_3402_:
{
uint8_t v___x_3406_; 
v___x_3406_ = l_Lean_LocalDecl_isLet(v_fst_3386_, v___x_3399_);
if (v___x_3406_ == 0)
{
lean_object* v_tempMark_3407_; lean_object* v_doneMark_3408_; lean_object* v_newDecls_3409_; lean_object* v_newArgs_3410_; lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3455_; 
v_tempMark_3407_ = lean_ctor_get(v___y_3403_, 0);
v_doneMark_3408_ = lean_ctor_get(v___y_3403_, 1);
v_newDecls_3409_ = lean_ctor_get(v___y_3403_, 2);
v_newArgs_3410_ = lean_ctor_get(v___y_3403_, 3);
v_isSharedCheck_3455_ = !lean_is_exclusive(v___y_3403_);
if (v_isSharedCheck_3455_ == 0)
{
v___x_3412_ = v___y_3403_;
v_isShared_3413_ = v_isSharedCheck_3455_;
goto v_resetjp_3411_;
}
else
{
lean_inc(v_newArgs_3410_);
lean_inc(v_newDecls_3409_);
lean_inc(v_doneMark_3408_);
lean_inc(v_tempMark_3407_);
lean_dec(v___y_3403_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3455_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3417_; 
v___x_3414_ = lean_box(0);
lean_inc(v___x_3393_);
v___x_3415_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(v_tempMark_3407_, v___x_3393_, v___x_3414_);
if (v_isShared_3413_ == 0)
{
lean_ctor_set(v___x_3412_, 0, v___x_3415_);
v___x_3417_ = v___x_3412_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v___x_3415_);
lean_ctor_set(v_reuseFailAlloc_3454_, 1, v_doneMark_3408_);
lean_ctor_set(v_reuseFailAlloc_3454_, 2, v_newDecls_3409_);
lean_ctor_set(v_reuseFailAlloc_3454_, 3, v_newArgs_3410_);
v___x_3417_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3418_ = l_Lean_LocalDecl_type(v_fst_3386_);
v___x_3419_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__1);
v___x_3420_ = lean_st_mk_ref(v___x_3419_);
v___x_3421_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3(v___f_3401_, v___x_3418_, v___x_3420_, v___x_3417_, v___y_3404_, v___y_3405_);
if (lean_ptr_tag(v___x_3421_) == 0)
{
lean_object* v_a_3422_; lean_object* v___x_3424_; uint8_t v_isShared_3425_; uint8_t v_isSharedCheck_3453_; 
v_a_3422_ = lean_ctor_get(v___x_3421_, 0);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___x_3421_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3424_ = v___x_3421_;
v_isShared_3425_ = v_isSharedCheck_3453_;
goto v_resetjp_3423_;
}
else
{
lean_inc(v_a_3422_);
lean_dec(v___x_3421_);
v___x_3424_ = lean_box(0);
v_isShared_3425_ = v_isSharedCheck_3453_;
goto v_resetjp_3423_;
}
v_resetjp_3423_:
{
lean_object* v_snd_3426_; lean_object* v___x_3428_; uint8_t v_isShared_3429_; uint8_t v_isSharedCheck_3451_; 
v_snd_3426_ = lean_ctor_get(v_a_3422_, 1);
v_isSharedCheck_3451_ = !lean_is_exclusive(v_a_3422_);
if (v_isSharedCheck_3451_ == 0)
{
lean_object* v_unused_3452_; 
v_unused_3452_ = lean_ctor_get(v_a_3422_, 0);
lean_dec(v_unused_3452_);
v___x_3428_ = v_a_3422_;
v_isShared_3429_ = v_isSharedCheck_3451_;
goto v_resetjp_3427_;
}
else
{
lean_inc(v_snd_3426_);
lean_dec(v_a_3422_);
v___x_3428_ = lean_box(0);
v_isShared_3429_ = v_isSharedCheck_3451_;
goto v_resetjp_3427_;
}
v_resetjp_3427_:
{
lean_object* v___x_3430_; lean_object* v_tempMark_3431_; lean_object* v_doneMark_3432_; lean_object* v_newDecls_3433_; lean_object* v_newArgs_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3450_; 
v___x_3430_ = lean_st_ref_get(v___x_3420_);
lean_dec(v___x_3420_);
lean_dec(v___x_3430_);
v_tempMark_3431_ = lean_ctor_get(v_snd_3426_, 0);
v_doneMark_3432_ = lean_ctor_get(v_snd_3426_, 1);
v_newDecls_3433_ = lean_ctor_get(v_snd_3426_, 2);
v_newArgs_3434_ = lean_ctor_get(v_snd_3426_, 3);
v_isSharedCheck_3450_ = !lean_is_exclusive(v_snd_3426_);
if (v_isSharedCheck_3450_ == 0)
{
v___x_3436_ = v_snd_3426_;
v_isShared_3437_ = v_isSharedCheck_3450_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_newArgs_3434_);
lean_inc(v_newDecls_3433_);
lean_inc(v_doneMark_3432_);
lean_inc(v_tempMark_3431_);
lean_dec(v_snd_3426_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3450_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3442_; 
v___x_3438_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(v_doneMark_3432_, v___x_3393_, v___x_3414_);
v___x_3439_ = lean_array_push(v_newDecls_3433_, v_fst_3386_);
v___x_3440_ = lean_array_push(v_newArgs_3434_, v_snd_3387_);
if (v_isShared_3437_ == 0)
{
lean_ctor_set(v___x_3436_, 3, v___x_3440_);
lean_ctor_set(v___x_3436_, 2, v___x_3439_);
lean_ctor_set(v___x_3436_, 1, v___x_3438_);
v___x_3442_ = v___x_3436_;
goto v_reusejp_3441_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v_tempMark_3431_);
lean_ctor_set(v_reuseFailAlloc_3449_, 1, v___x_3438_);
lean_ctor_set(v_reuseFailAlloc_3449_, 2, v___x_3439_);
lean_ctor_set(v_reuseFailAlloc_3449_, 3, v___x_3440_);
v___x_3442_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3441_;
}
v_reusejp_3441_:
{
lean_object* v___x_3444_; 
if (v_isShared_3429_ == 0)
{
lean_ctor_set(v___x_3428_, 1, v___x_3442_);
lean_ctor_set(v___x_3428_, 0, v___x_3414_);
v___x_3444_ = v___x_3428_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3448_; 
v_reuseFailAlloc_3448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3448_, 0, v___x_3414_);
lean_ctor_set(v_reuseFailAlloc_3448_, 1, v___x_3442_);
v___x_3444_ = v_reuseFailAlloc_3448_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
lean_object* v___x_3446_; 
if (v_isShared_3425_ == 0)
{
lean_ctor_set(v___x_3424_, 0, v___x_3444_);
v___x_3446_ = v___x_3424_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v___x_3444_);
v___x_3446_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
return v___x_3446_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_3420_);
lean_dec(v___x_3393_);
lean_dec(v_snd_3387_);
lean_dec(v_fst_3386_);
return v___x_3421_;
}
}
}
}
else
{
lean_object* v___x_3456_; lean_object* v___x_3457_; 
lean_dec_ref(v___f_3401_);
lean_dec(v___x_3393_);
lean_dec(v_snd_3387_);
lean_dec(v_fst_3386_);
v___x_3456_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__5);
v___x_3457_ = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__4(v___x_3456_, v___y_3403_, v___y_3404_, v___y_3405_);
return v___x_3457_;
}
}
v___jp_3458_:
{
uint8_t v___x_3463_; 
v___x_3463_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_tempMark_3460_, v___x_3393_);
lean_dec_ref(v_tempMark_3460_);
if (v___x_3463_ == 0)
{
v___y_3403_ = v___y_3459_;
v___y_3404_ = v___y_3461_;
v___y_3405_ = v___y_3462_;
goto v___jp_3402_;
}
else
{
lean_object* v___x_3464_; lean_object* v___x_3465_; 
lean_dec_ref(v___y_3459_);
v___x_3464_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__7);
v___x_3465_ = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(v___x_3464_, v___y_3461_, v___y_3462_);
if (lean_ptr_tag(v___x_3465_) == 0)
{
lean_object* v_a_3466_; lean_object* v_snd_3467_; 
v_a_3466_ = lean_ctor_get(v___x_3465_, 0);
lean_inc(v_a_3466_);
lean_dec_ref_known(v___x_3465_, 1);
v_snd_3467_ = lean_ctor_get(v_a_3466_, 1);
lean_inc(v_snd_3467_);
lean_dec(v_a_3466_);
v___y_3403_ = v_snd_3467_;
v___y_3404_ = v___y_3461_;
v___y_3405_ = v___y_3462_;
goto v___jp_3402_;
}
else
{
lean_dec_ref(v___f_3401_);
lean_dec(v___x_3393_);
lean_dec(v_snd_3387_);
lean_dec(v_fst_3386_);
return v___x_3465_;
}
}
}
}
else
{
lean_object* v___x_3484_; lean_object* v___x_3486_; 
lean_dec(v___x_3393_);
lean_dec(v_snd_3387_);
lean_dec(v_fst_3386_);
lean_dec_ref(v_m_3375_);
v___x_3484_ = lean_box(0);
if (v_isShared_3390_ == 0)
{
lean_ctor_set(v___x_3389_, 1, v_a_3377_);
lean_ctor_set(v___x_3389_, 0, v___x_3484_);
v___x_3486_ = v___x_3389_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v___x_3484_);
lean_ctor_set(v_reuseFailAlloc_3490_, 1, v_a_3377_);
v___x_3486_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
lean_object* v___x_3488_; 
if (v_isShared_3385_ == 0)
{
lean_ctor_set_tag(v___x_3384_, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3486_);
v___x_3488_ = v___x_3384_;
goto v_reusejp_3487_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v___x_3486_);
v___x_3488_ = v_reuseFailAlloc_3489_;
goto v_reusejp_3487_;
}
v_reusejp_3487_:
{
return v___x_3488_;
}
}
}
}
}
}
else
{
lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
lean_dec(v___x_3381_);
lean_dec_ref(v_m_3375_);
v___x_3493_ = lean_box(0);
v___x_3494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3494_, 0, v___x_3493_);
lean_ctor_set(v___x_3494_, 1, v_a_3377_);
v___x_3495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3495_, 0, v___x_3494_);
return v___x_3495_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___lam__0(uint8_t v___x_3496_, lean_object* v_m_3497_, lean_object* v_e_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_){
_start:
{
lean_object* v___y_3504_; uint8_t v___x_3508_; 
v___x_3508_ = l_Lean_Expr_hasFVar(v_e_3498_);
if (v___x_3508_ == 0)
{
lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; 
lean_dec_ref(v_m_3497_);
v___x_3509_ = lean_box(v___x_3508_);
v___x_3510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3510_, 0, v___x_3509_);
lean_ctor_set(v___x_3510_, 1, v___y_3499_);
v___x_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3511_, 0, v___x_3510_);
return v___x_3511_;
}
else
{
uint8_t v___x_3512_; 
v___x_3512_ = l_Lean_Expr_isFVar(v_e_3498_);
if (v___x_3512_ == 0)
{
lean_dec_ref(v_m_3497_);
v___y_3504_ = v___y_3499_;
goto v___jp_3503_;
}
else
{
lean_object* v___x_3513_; lean_object* v___x_3514_; 
v___x_3513_ = l_Lean_Expr_fvarId_x21(v_e_3498_);
v___x_3514_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(v_m_3497_, v___x_3513_, v___y_3499_, v___y_3500_, v___y_3501_);
lean_dec(v___x_3513_);
if (lean_ptr_tag(v___x_3514_) == 0)
{
lean_object* v_a_3515_; lean_object* v_snd_3516_; 
v_a_3515_ = lean_ctor_get(v___x_3514_, 0);
lean_inc(v_a_3515_);
lean_dec_ref_known(v___x_3514_, 1);
v_snd_3516_ = lean_ctor_get(v_a_3515_, 1);
lean_inc(v_snd_3516_);
lean_dec(v_a_3515_);
v___y_3504_ = v_snd_3516_;
goto v___jp_3503_;
}
else
{
lean_object* v_a_3517_; lean_object* v___x_3519_; uint8_t v_isShared_3520_; uint8_t v_isSharedCheck_3524_; 
v_a_3517_ = lean_ctor_get(v___x_3514_, 0);
v_isSharedCheck_3524_ = !lean_is_exclusive(v___x_3514_);
if (v_isSharedCheck_3524_ == 0)
{
v___x_3519_ = v___x_3514_;
v_isShared_3520_ = v_isSharedCheck_3524_;
goto v_resetjp_3518_;
}
else
{
lean_inc(v_a_3517_);
lean_dec(v___x_3514_);
v___x_3519_ = lean_box(0);
v_isShared_3520_ = v_isSharedCheck_3524_;
goto v_resetjp_3518_;
}
v_resetjp_3518_:
{
lean_object* v___x_3522_; 
if (v_isShared_3520_ == 0)
{
v___x_3522_ = v___x_3519_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v_a_3517_);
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
v___jp_3503_:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; 
v___x_3505_ = lean_box(v___x_3496_);
v___x_3506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
lean_ctor_set(v___x_3506_, 1, v___y_3504_);
v___x_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3507_, 0, v___x_3506_);
return v___x_3507_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___boxed(lean_object* v_m_3525_, lean_object* v_fvarId_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_){
_start:
{
lean_object* v_res_3531_; 
v_res_3531_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(v_m_3525_, v_fvarId_3526_, v_a_3527_, v_a_3528_, v_a_3529_);
lean_dec(v_a_3529_);
lean_dec_ref(v_a_3528_);
lean_dec(v_fvarId_3526_);
return v_res_3531_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0(lean_object* v_00_u03b2_3532_, lean_object* v_m_3533_, lean_object* v_a_3534_){
_start:
{
lean_object* v___x_3535_; 
v___x_3535_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___redArg(v_m_3533_, v_a_3534_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0___boxed(lean_object* v_00_u03b2_3536_, lean_object* v_m_3537_, lean_object* v_a_3538_){
_start:
{
lean_object* v_res_3539_; 
v_res_3539_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0(v_00_u03b2_3536_, v_m_3537_, v_a_3538_);
lean_dec(v_a_3538_);
lean_dec_ref(v_m_3537_);
return v_res_3539_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1(lean_object* v_00_u03b2_3540_, lean_object* v_m_3541_, lean_object* v_a_3542_){
_start:
{
uint8_t v___x_3543_; 
v___x_3543_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___redArg(v_m_3541_, v_a_3542_);
return v___x_3543_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1___boxed(lean_object* v_00_u03b2_3544_, lean_object* v_m_3545_, lean_object* v_a_3546_){
_start:
{
uint8_t v_res_3547_; lean_object* v_r_3548_; 
v_res_3547_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1(v_00_u03b2_3544_, v_m_3545_, v_a_3546_);
lean_dec(v_a_3546_);
lean_dec_ref(v_m_3545_);
v_r_3548_ = lean_box(v_res_3547_);
return v_r_3548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2(lean_object* v_00_u03b2_3549_, lean_object* v_m_3550_, lean_object* v_a_3551_, lean_object* v_b_3552_){
_start:
{
lean_object* v___x_3553_; 
v___x_3553_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2___redArg(v_m_3550_, v_a_3551_, v_b_3552_);
return v___x_3553_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5(lean_object* v_00_u03b1_3554_, lean_object* v_msg_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_){
_start:
{
lean_object* v___x_3560_; 
v___x_3560_ = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___redArg(v_msg_3555_, v___y_3557_, v___y_3558_);
return v___x_3560_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5___boxed(lean_object* v_00_u03b1_3561_, lean_object* v_msg_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_){
_start:
{
lean_object* v_res_3567_; 
v_res_3567_ = l_Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5(v_00_u03b1_3561_, v_msg_3562_, v___y_3563_, v___y_3564_, v___y_3565_);
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3564_);
lean_dec_ref(v___y_3563_);
return v_res_3567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0(lean_object* v_00_u03b2_3568_, lean_object* v_a_3569_, lean_object* v_x_3570_){
_start:
{
lean_object* v___x_3571_; 
v___x_3571_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___redArg(v_a_3569_, v_x_3570_);
return v___x_3571_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3572_, lean_object* v_a_3573_, lean_object* v_x_3574_){
_start:
{
lean_object* v_res_3575_; 
v_res_3575_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__0_spec__0(v_00_u03b2_3572_, v_a_3573_, v_x_3574_);
lean_dec(v_x_3574_);
lean_dec(v_a_3573_);
return v_res_3575_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2(lean_object* v_00_u03b2_3576_, lean_object* v_a_3577_, lean_object* v_x_3578_){
_start:
{
uint8_t v___x_3579_; 
v___x_3579_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_3577_, v_x_3578_);
return v___x_3579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3580_, lean_object* v_a_3581_, lean_object* v_x_3582_){
_start:
{
uint8_t v_res_3583_; lean_object* v_r_3584_; 
v_res_3583_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2(v_00_u03b2_3580_, v_a_3581_, v_x_3582_);
lean_dec(v_x_3582_);
lean_dec(v_a_3581_);
v_r_3584_ = lean_box(v_res_3583_);
return v_r_3584_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4(lean_object* v_00_u03b2_3585_, lean_object* v_data_3586_){
_start:
{
lean_object* v___x_3587_; 
v___x_3587_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(v_data_3586_);
return v___x_3587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6(lean_object* v_00_u03b2_3588_, lean_object* v_m_3589_, lean_object* v_a_3590_){
_start:
{
lean_object* v___x_3591_; 
v___x_3591_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___redArg(v_m_3589_, v_a_3590_);
return v___x_3591_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3592_, lean_object* v_m_3593_, lean_object* v_a_3594_){
_start:
{
lean_object* v_res_3595_; 
v_res_3595_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6(v_00_u03b2_3592_, v_m_3593_, v_a_3594_);
lean_dec_ref(v_a_3594_);
lean_dec_ref(v_m_3593_);
return v_res_3595_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7(lean_object* v_00_u03b2_3596_, lean_object* v_m_3597_, lean_object* v_a_3598_, lean_object* v_b_3599_){
_start:
{
lean_object* v___x_3600_; 
v___x_3600_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7___redArg(v_m_3597_, v_a_3598_, v_b_3599_);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_3601_, lean_object* v_i_3602_, lean_object* v_source_3603_, lean_object* v_target_3604_){
_start:
{
lean_object* v___x_3605_; 
v___x_3605_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6___redArg(v_i_3602_, v_source_3603_, v_target_3604_);
return v___x_3605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_3606_, lean_object* v_a_3607_, lean_object* v_x_3608_){
_start:
{
lean_object* v___x_3609_; 
v___x_3609_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___redArg(v_a_3607_, v_x_3608_);
return v___x_3609_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3610_, lean_object* v_a_3611_, lean_object* v_x_3612_){
_start:
{
lean_object* v_res_3613_; 
v_res_3613_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__6_spec__9(v_00_u03b2_3610_, v_a_3611_, v_x_3612_);
lean_dec(v_x_3612_);
lean_dec_ref(v_a_3611_);
return v_res_3613_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11(lean_object* v_00_u03b2_3614_, lean_object* v_a_3615_, lean_object* v_x_3616_){
_start:
{
uint8_t v___x_3617_; 
v___x_3617_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___redArg(v_a_3615_, v_x_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11___boxed(lean_object* v_00_u03b2_3618_, lean_object* v_a_3619_, lean_object* v_x_3620_){
_start:
{
uint8_t v_res_3621_; lean_object* v_r_3622_; 
v_res_3621_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__11(v_00_u03b2_3618_, v_a_3619_, v_x_3620_);
lean_dec(v_x_3620_);
lean_dec_ref(v_a_3619_);
v_r_3622_ = lean_box(v_res_3621_);
return v_r_3622_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12(lean_object* v_00_u03b2_3623_, lean_object* v_data_3624_){
_start:
{
lean_object* v___x_3625_; 
v___x_3625_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12___redArg(v_data_3624_);
return v___x_3625_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13(lean_object* v_00_u03b2_3626_, lean_object* v_a_3627_, lean_object* v_b_3628_, lean_object* v_x_3629_){
_start:
{
lean_object* v___x_3630_; 
v___x_3630_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__13___redArg(v_a_3627_, v_b_3628_, v_x_3629_);
return v___x_3630_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11(lean_object* v_00_u03b2_3631_, lean_object* v_x_3632_, lean_object* v_x_3633_){
_start:
{
lean_object* v___x_3634_; 
v___x_3634_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4_spec__6_spec__11___redArg(v_x_3632_, v_x_3633_);
return v___x_3634_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17(lean_object* v_00_u03b2_3635_, lean_object* v_i_3636_, lean_object* v_source_3637_, lean_object* v_target_3638_){
_start:
{
lean_object* v___x_3639_; 
v___x_3639_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17___redArg(v_i_3636_, v_source_3637_, v_target_3638_);
return v___x_3639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18(lean_object* v_00_u03b2_3640_, lean_object* v_x_3641_, lean_object* v_x_3642_){
_start:
{
lean_object* v___x_3643_; 
v___x_3643_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__3_spec__7_spec__12_spec__17_spec__18___redArg(v_x_3641_, v_x_3642_);
return v___x_3643_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(lean_object* v_msg_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_){
_start:
{
lean_object* v___f_3649_; lean_object* v___x_6175__overap_3650_; lean_object* v___x_3651_; 
v___f_3649_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___closed__0));
v___x_6175__overap_3650_ = lean_panic_fn_borrowed(v___f_3649_, v_msg_3645_);
lean_inc(v___y_3647_);
lean_inc_ref(v___y_3646_);
v___x_3651_ = lean_apply_3(v___x_6175__overap_3650_, v___y_3646_, v___y_3647_, lean_box(0));
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1___boxed(lean_object* v_msg_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_){
_start:
{
lean_object* v_res_3656_; 
v_res_3656_ = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(v_msg_3652_, v___y_3653_, v___y_3654_);
lean_dec(v___y_3654_);
lean_dec_ref(v___y_3653_);
return v_res_3656_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(lean_object* v_newDecls_3657_, lean_object* v_newArgs_3658_, lean_object* v_____r_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_){
_start:
{
lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; 
v___x_3664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3664_, 0, v_newDecls_3657_);
lean_ctor_set(v___x_3664_, 1, v_newArgs_3658_);
v___x_3665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
lean_ctor_set(v___x_3665_, 1, v___y_3660_);
v___x_3666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3666_, 0, v___x_3665_);
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0___boxed(lean_object* v_newDecls_3667_, lean_object* v_newArgs_3668_, lean_object* v_____r_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_){
_start:
{
lean_object* v_res_3674_; 
v_res_3674_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(v_newDecls_3667_, v_newArgs_3668_, v_____r_3669_, v___y_3670_, v___y_3671_, v___y_3672_);
lean_dec(v___y_3672_);
lean_dec_ref(v___y_3671_);
return v_res_3674_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(lean_object* v_cls_3675_, lean_object* v_msg_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_){
_start:
{
lean_object* v_ref_3680_; lean_object* v___x_3681_; lean_object* v_a_3682_; lean_object* v___x_3684_; uint8_t v_isShared_3685_; uint8_t v_isSharedCheck_3727_; 
v_ref_3680_ = lean_ctor_get(v___y_3677_, 2);
v___x_3681_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__5_spec__10(v_msg_3676_, v___y_3677_, v___y_3678_);
v_a_3682_ = lean_ctor_get(v___x_3681_, 0);
v_isSharedCheck_3727_ = !lean_is_exclusive(v___x_3681_);
if (v_isSharedCheck_3727_ == 0)
{
v___x_3684_ = v___x_3681_;
v_isShared_3685_ = v_isSharedCheck_3727_;
goto v_resetjp_3683_;
}
else
{
lean_inc(v_a_3682_);
lean_dec(v___x_3681_);
v___x_3684_ = lean_box(0);
v_isShared_3685_ = v_isSharedCheck_3727_;
goto v_resetjp_3683_;
}
v_resetjp_3683_:
{
lean_object* v___x_3686_; lean_object* v_traceState_3687_; lean_object* v_env_3688_; lean_object* v_nextMacroScope_3689_; lean_object* v_ngen_3690_; lean_object* v_auxDeclNGen_3691_; lean_object* v_cache_3692_; lean_object* v_recordedDeps_3693_; lean_object* v_messages_3694_; lean_object* v_infoState_3695_; lean_object* v_snapshotTasks_3696_; lean_object* v___x_3698_; uint8_t v_isShared_3699_; uint8_t v_isSharedCheck_3726_; 
v___x_3686_ = lean_st_ref_take(v___y_3678_);
v_traceState_3687_ = lean_ctor_get(v___x_3686_, 4);
v_env_3688_ = lean_ctor_get(v___x_3686_, 0);
v_nextMacroScope_3689_ = lean_ctor_get(v___x_3686_, 1);
v_ngen_3690_ = lean_ctor_get(v___x_3686_, 2);
v_auxDeclNGen_3691_ = lean_ctor_get(v___x_3686_, 3);
v_cache_3692_ = lean_ctor_get(v___x_3686_, 5);
v_recordedDeps_3693_ = lean_ctor_get(v___x_3686_, 6);
v_messages_3694_ = lean_ctor_get(v___x_3686_, 7);
v_infoState_3695_ = lean_ctor_get(v___x_3686_, 8);
v_snapshotTasks_3696_ = lean_ctor_get(v___x_3686_, 9);
v_isSharedCheck_3726_ = !lean_is_exclusive(v___x_3686_);
if (v_isSharedCheck_3726_ == 0)
{
v___x_3698_ = v___x_3686_;
v_isShared_3699_ = v_isSharedCheck_3726_;
goto v_resetjp_3697_;
}
else
{
lean_inc(v_snapshotTasks_3696_);
lean_inc(v_infoState_3695_);
lean_inc(v_messages_3694_);
lean_inc(v_recordedDeps_3693_);
lean_inc(v_cache_3692_);
lean_inc(v_traceState_3687_);
lean_inc(v_auxDeclNGen_3691_);
lean_inc(v_ngen_3690_);
lean_inc(v_nextMacroScope_3689_);
lean_inc(v_env_3688_);
lean_dec(v___x_3686_);
v___x_3698_ = lean_box(0);
v_isShared_3699_ = v_isSharedCheck_3726_;
goto v_resetjp_3697_;
}
v_resetjp_3697_:
{
uint64_t v_tid_3700_; lean_object* v_traces_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3725_; 
v_tid_3700_ = lean_ctor_get_uint64(v_traceState_3687_, sizeof(void*)*1);
v_traces_3701_ = lean_ctor_get(v_traceState_3687_, 0);
v_isSharedCheck_3725_ = !lean_is_exclusive(v_traceState_3687_);
if (v_isSharedCheck_3725_ == 0)
{
v___x_3703_ = v_traceState_3687_;
v_isShared_3704_ = v_isSharedCheck_3725_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_traces_3701_);
lean_dec(v_traceState_3687_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3725_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
lean_object* v___x_3705_; lean_object* v___x_3706_; double v___x_3707_; uint8_t v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3716_; 
v___x_3705_ = lean_box(0);
v___x_3706_ = lean_box(0);
v___x_3707_ = lean_float_of_bits(0ULL);
v___x_3708_ = 0;
v___x_3709_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0));
v___x_3710_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3710_, 0, v_cls_3675_);
lean_ctor_set(v___x_3710_, 1, v___x_3706_);
lean_ctor_set(v___x_3710_, 2, v___x_3709_);
lean_ctor_set_float(v___x_3710_, sizeof(void*)*3, v___x_3707_);
lean_ctor_set_float(v___x_3710_, sizeof(void*)*3 + 8, v___x_3707_);
lean_ctor_set_uint8(v___x_3710_, sizeof(void*)*3 + 16, v___x_3708_);
v___x_3711_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__1));
v___x_3712_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3712_, 0, v___x_3710_);
lean_ctor_set(v___x_3712_, 1, v_a_3682_);
lean_ctor_set(v___x_3712_, 2, v___x_3711_);
lean_inc(v_ref_3680_);
v___x_3713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3713_, 0, v_ref_3680_);
lean_ctor_set(v___x_3713_, 1, v___x_3712_);
v___x_3714_ = l_Lean_PersistentArray_push___redArg(v_traces_3701_, v___x_3713_);
if (v_isShared_3704_ == 0)
{
lean_ctor_set(v___x_3703_, 0, v___x_3714_);
v___x_3716_ = v___x_3703_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v___x_3714_);
lean_ctor_set_uint64(v_reuseFailAlloc_3724_, sizeof(void*)*1, v_tid_3700_);
v___x_3716_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
lean_object* v___x_3718_; 
if (v_isShared_3699_ == 0)
{
lean_ctor_set(v___x_3698_, 4, v___x_3716_);
v___x_3718_ = v___x_3698_;
goto v_reusejp_3717_;
}
else
{
lean_object* v_reuseFailAlloc_3723_; 
v_reuseFailAlloc_3723_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3723_, 0, v_env_3688_);
lean_ctor_set(v_reuseFailAlloc_3723_, 1, v_nextMacroScope_3689_);
lean_ctor_set(v_reuseFailAlloc_3723_, 2, v_ngen_3690_);
lean_ctor_set(v_reuseFailAlloc_3723_, 3, v_auxDeclNGen_3691_);
lean_ctor_set(v_reuseFailAlloc_3723_, 4, v___x_3716_);
lean_ctor_set(v_reuseFailAlloc_3723_, 5, v_cache_3692_);
lean_ctor_set(v_reuseFailAlloc_3723_, 6, v_recordedDeps_3693_);
lean_ctor_set(v_reuseFailAlloc_3723_, 7, v_messages_3694_);
lean_ctor_set(v_reuseFailAlloc_3723_, 8, v_infoState_3695_);
lean_ctor_set(v_reuseFailAlloc_3723_, 9, v_snapshotTasks_3696_);
v___x_3718_ = v_reuseFailAlloc_3723_;
goto v_reusejp_3717_;
}
v_reusejp_3717_:
{
lean_object* v___x_3719_; lean_object* v___x_3721_; 
v___x_3719_ = lean_st_ref_put(v___y_3678_, v___x_3718_);
if (v_isShared_3685_ == 0)
{
lean_ctor_set(v___x_3684_, 0, v___x_3705_);
v___x_3721_ = v___x_3684_;
goto v_reusejp_3720_;
}
else
{
lean_object* v_reuseFailAlloc_3722_; 
v_reuseFailAlloc_3722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3722_, 0, v___x_3705_);
v___x_3721_ = v_reuseFailAlloc_3722_;
goto v_reusejp_3720_;
}
v_reusejp_3720_:
{
return v___x_3721_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6___boxed(lean_object* v_cls_3728_, lean_object* v_msg_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(v_cls_3728_, v_msg_3729_, v___y_3730_, v___y_3731_);
lean_dec(v___y_3731_);
lean_dec_ref(v___y_3730_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(size_t v_sz_3734_, size_t v_i_3735_, lean_object* v_bs_3736_){
_start:
{
uint8_t v___x_3737_; 
v___x_3737_ = lean_usize_dec_lt(v_i_3735_, v_sz_3734_);
if (v___x_3737_ == 0)
{
return v_bs_3736_;
}
else
{
lean_object* v_v_3738_; lean_object* v___x_3739_; lean_object* v_bs_x27_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; size_t v___x_3743_; size_t v___x_3744_; lean_object* v___x_3745_; 
v_v_3738_ = lean_array_uget(v_bs_3736_, v_i_3735_);
v___x_3739_ = lean_unsigned_to_nat(0u);
v_bs_x27_3740_ = lean_array_uset(v_bs_3736_, v_i_3735_, v___x_3739_);
v___x_3741_ = l_Lean_LocalDecl_fvarId(v_v_3738_);
lean_dec(v_v_3738_);
v___x_3742_ = l_Lean_mkFVar(v___x_3741_);
v___x_3743_ = ((size_t)1ULL);
v___x_3744_ = lean_usize_add(v_i_3735_, v___x_3743_);
v___x_3745_ = lean_array_uset(v_bs_x27_3740_, v_i_3735_, v___x_3742_);
v_i_3735_ = v___x_3744_;
v_bs_3736_ = v___x_3745_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4___boxed(lean_object* v_sz_3747_, lean_object* v_i_3748_, lean_object* v_bs_3749_){
_start:
{
size_t v_sz_boxed_3750_; size_t v_i_boxed_3751_; lean_object* v_res_3752_; 
v_sz_boxed_3750_ = lean_unbox_usize(v_sz_3747_);
lean_dec(v_sz_3747_);
v_i_boxed_3751_ = lean_unbox_usize(v_i_3748_);
lean_dec(v_i_3748_);
v_res_3752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(v_sz_boxed_3750_, v_i_boxed_3751_, v_bs_3749_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(lean_object* v___x_3753_, lean_object* v_as_3754_, size_t v_sz_3755_, size_t v_i_3756_, lean_object* v_b_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_){
_start:
{
uint8_t v___x_3762_; 
v___x_3762_ = lean_usize_dec_lt(v_i_3756_, v_sz_3755_);
if (v___x_3762_ == 0)
{
lean_object* v___x_3763_; lean_object* v___x_3764_; 
lean_dec_ref(v___x_3753_);
v___x_3763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3763_, 0, v_b_3757_);
lean_ctor_set(v___x_3763_, 1, v___y_3758_);
v___x_3764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3764_, 0, v___x_3763_);
return v___x_3764_;
}
else
{
lean_object* v___x_3765_; lean_object* v_a_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3765_ = lean_box(0);
v_a_3766_ = lean_array_uget_borrowed(v_as_3754_, v_i_3756_);
v___x_3767_ = l_Lean_LocalDecl_fvarId(v_a_3766_);
lean_inc_ref(v___x_3753_);
v___x_3768_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit(v___x_3753_, v___x_3767_, v___y_3758_, v___y_3759_, v___y_3760_);
lean_dec(v___x_3767_);
if (lean_ptr_tag(v___x_3768_) == 0)
{
lean_object* v_a_3769_; lean_object* v_snd_3770_; size_t v___x_3771_; size_t v___x_3772_; 
v_a_3769_ = lean_ctor_get(v___x_3768_, 0);
lean_inc(v_a_3769_);
lean_dec_ref_known(v___x_3768_, 1);
v_snd_3770_ = lean_ctor_get(v_a_3769_, 1);
lean_inc(v_snd_3770_);
lean_dec(v_a_3769_);
v___x_3771_ = ((size_t)1ULL);
v___x_3772_ = lean_usize_add(v_i_3756_, v___x_3771_);
v_i_3756_ = v___x_3772_;
v_b_3757_ = v___x_3765_;
v___y_3758_ = v_snd_3770_;
goto _start;
}
else
{
lean_dec_ref(v___x_3753_);
return v___x_3768_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3___boxed(lean_object* v___x_3774_, lean_object* v_as_3775_, lean_object* v_sz_3776_, lean_object* v_i_3777_, lean_object* v_b_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_){
_start:
{
size_t v_sz_boxed_3783_; size_t v_i_boxed_3784_; lean_object* v_res_3785_; 
v_sz_boxed_3783_ = lean_unbox_usize(v_sz_3776_);
lean_dec(v_sz_3776_);
v_i_boxed_3784_ = lean_unbox_usize(v_i_3777_);
lean_dec(v_i_3777_);
v_res_3785_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(v___x_3774_, v_as_3775_, v_sz_boxed_3783_, v_i_boxed_3784_, v_b_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
lean_dec(v___y_3781_);
lean_dec_ref(v___y_3780_);
lean_dec_ref(v_as_3775_);
return v_res_3785_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__5(lean_object* v_a_3786_, lean_object* v_a_3787_){
_start:
{
if (!lean_is_scalar(v_a_3786_))
{
lean_object* v_head_3789_; lean_object* v_tail_3790_; lean_object* v___x_3792_; uint8_t v_isShared_3793_; uint8_t v_isSharedCheck_3799_; 
v_head_3789_ = lean_ctor_get(v_a_3786_, 0);
v_tail_3790_ = lean_ctor_get(v_a_3786_, 1);
v_isSharedCheck_3799_ = !lean_is_exclusive(v_a_3786_);
if (v_isSharedCheck_3799_ == 0)
{
v___x_3792_ = v_a_3786_;
v_isShared_3793_ = v_isSharedCheck_3799_;
goto v_resetjp_3791_;
}
else
{
lean_inc(v_tail_3790_);
lean_inc(v_head_3789_);
lean_dec(v_a_3786_);
v___x_3792_ = lean_box(0);
v_isShared_3793_ = v_isSharedCheck_3799_;
goto v_resetjp_3791_;
}
v_resetjp_3791_:
{
lean_object* v___x_3794_; lean_object* v___x_3796_; 
v___x_3794_ = l_Lean_MessageData_ofExpr(v_head_3789_);
if (v_isShared_3793_ == 0)
{
lean_ctor_set(v___x_3792_, 1, v_a_3787_);
lean_ctor_set(v___x_3792_, 0, v___x_3794_);
v___x_3796_ = v___x_3792_;
goto v_reusejp_3795_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v___x_3794_);
lean_ctor_set(v_reuseFailAlloc_3798_, 1, v_a_3787_);
v___x_3796_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3795_;
}
v_reusejp_3795_:
{
v_a_3786_ = v_tail_3790_;
v_a_3787_ = v___x_3796_;
goto _start;
}
}
}
else
{
lean_object* v___x_3788_; 
v___x_3788_ = l_List_reverse___redArg(v_a_3787_);
return v___x_3788_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(lean_object* v_a_3800_, lean_object* v_b_3801_, lean_object* v_x_3802_){
_start:
{
if (!lean_is_scalar(v_x_3802_))
{
lean_object* v_key_3803_; lean_object* v_value_3804_; lean_object* v_tail_3805_; lean_object* v___x_3807_; uint8_t v_isShared_3808_; uint8_t v_isSharedCheck_3817_; 
v_key_3803_ = lean_ctor_get(v_x_3802_, 0);
v_value_3804_ = lean_ctor_get(v_x_3802_, 1);
v_tail_3805_ = lean_ctor_get(v_x_3802_, 2);
v_isSharedCheck_3817_ = !lean_is_exclusive(v_x_3802_);
if (v_isSharedCheck_3817_ == 0)
{
v___x_3807_ = v_x_3802_;
v_isShared_3808_ = v_isSharedCheck_3817_;
goto v_resetjp_3806_;
}
else
{
lean_inc(v_tail_3805_);
lean_inc(v_value_3804_);
lean_inc(v_key_3803_);
lean_dec(v_x_3802_);
v___x_3807_ = lean_box(0);
v_isShared_3808_ = v_isSharedCheck_3817_;
goto v_resetjp_3806_;
}
v_resetjp_3806_:
{
uint8_t v___x_3809_; 
v___x_3809_ = l_Lean_instBEqFVarId_beq(v_key_3803_, v_a_3800_);
if (v___x_3809_ == 0)
{
lean_object* v___x_3810_; lean_object* v___x_3812_; 
v___x_3810_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(v_a_3800_, v_b_3801_, v_tail_3805_);
if (v_isShared_3808_ == 0)
{
lean_ctor_set(v___x_3807_, 2, v___x_3810_);
v___x_3812_ = v___x_3807_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v_key_3803_);
lean_ctor_set(v_reuseFailAlloc_3813_, 1, v_value_3804_);
lean_ctor_set(v_reuseFailAlloc_3813_, 2, v___x_3810_);
v___x_3812_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
return v___x_3812_;
}
}
else
{
lean_object* v___x_3815_; 
lean_dec(v_value_3804_);
lean_dec(v_key_3803_);
if (v_isShared_3808_ == 0)
{
lean_ctor_set(v___x_3807_, 1, v_b_3801_);
lean_ctor_set(v___x_3807_, 0, v_a_3800_);
v___x_3815_ = v___x_3807_;
goto v_reusejp_3814_;
}
else
{
lean_object* v_reuseFailAlloc_3816_; 
v_reuseFailAlloc_3816_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3816_, 0, v_a_3800_);
lean_ctor_set(v_reuseFailAlloc_3816_, 1, v_b_3801_);
lean_ctor_set(v_reuseFailAlloc_3816_, 2, v_tail_3805_);
v___x_3815_ = v_reuseFailAlloc_3816_;
goto v_reusejp_3814_;
}
v_reusejp_3814_:
{
return v___x_3815_;
}
}
}
}
else
{
lean_dec(v_b_3801_);
lean_dec(v_a_3800_);
return v_x_3802_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(lean_object* v_m_3818_, lean_object* v_a_3819_, lean_object* v_b_3820_){
_start:
{
lean_object* v_size_3821_; lean_object* v_buckets_3822_; lean_object* v___x_3824_; uint8_t v_isShared_3825_; uint8_t v_isSharedCheck_3865_; 
v_size_3821_ = lean_ctor_get(v_m_3818_, 0);
v_buckets_3822_ = lean_ctor_get(v_m_3818_, 1);
v_isSharedCheck_3865_ = !lean_is_exclusive(v_m_3818_);
if (v_isSharedCheck_3865_ == 0)
{
v___x_3824_ = v_m_3818_;
v_isShared_3825_ = v_isSharedCheck_3865_;
goto v_resetjp_3823_;
}
else
{
lean_inc(v_buckets_3822_);
lean_inc(v_size_3821_);
lean_dec(v_m_3818_);
v___x_3824_ = lean_box(0);
v_isShared_3825_ = v_isSharedCheck_3865_;
goto v_resetjp_3823_;
}
v_resetjp_3823_:
{
lean_object* v___x_3826_; uint64_t v___x_3827_; uint64_t v___x_3828_; uint64_t v___x_3829_; uint64_t v_fold_3830_; uint64_t v___x_3831_; uint64_t v___x_3832_; uint64_t v___x_3833_; size_t v___x_3834_; size_t v___x_3835_; size_t v___x_3836_; size_t v___x_3837_; size_t v___x_3838_; lean_object* v_bkt_3839_; uint8_t v___x_3840_; 
v___x_3826_ = lean_array_get_size(v_buckets_3822_);
v___x_3827_ = l_Lean_instHashableFVarId_hash(v_a_3819_);
v___x_3828_ = 32ULL;
v___x_3829_ = lean_uint64_shift_right(v___x_3827_, v___x_3828_);
v_fold_3830_ = lean_uint64_xor(v___x_3827_, v___x_3829_);
v___x_3831_ = 16ULL;
v___x_3832_ = lean_uint64_shift_right(v_fold_3830_, v___x_3831_);
v___x_3833_ = lean_uint64_xor(v_fold_3830_, v___x_3832_);
v___x_3834_ = lean_uint64_to_usize(v___x_3833_);
v___x_3835_ = lean_usize_of_nat(v___x_3826_);
v___x_3836_ = ((size_t)1ULL);
v___x_3837_ = lean_usize_sub(v___x_3835_, v___x_3836_);
v___x_3838_ = lean_usize_land(v___x_3834_, v___x_3837_);
v_bkt_3839_ = lean_array_uget_borrowed(v_buckets_3822_, v___x_3838_);
v___x_3840_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__1_spec__2___redArg(v_a_3819_, v_bkt_3839_);
if (v___x_3840_ == 0)
{
lean_object* v___x_3841_; lean_object* v_size_x27_3842_; lean_object* v___x_3843_; lean_object* v_buckets_x27_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; uint8_t v___x_3850_; 
v___x_3841_ = lean_unsigned_to_nat(1u);
v_size_x27_3842_ = lean_nat_add(v_size_3821_, v___x_3841_);
lean_dec(v_size_3821_);
lean_inc(v_bkt_3839_);
v___x_3843_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3843_, 0, v_a_3819_);
lean_ctor_set(v___x_3843_, 1, v_b_3820_);
lean_ctor_set(v___x_3843_, 2, v_bkt_3839_);
v_buckets_x27_3844_ = lean_array_uset(v_buckets_3822_, v___x_3838_, v___x_3843_);
v___x_3845_ = lean_unsigned_to_nat(4u);
v___x_3846_ = lean_nat_mul(v_size_x27_3842_, v___x_3845_);
v___x_3847_ = lean_unsigned_to_nat(3u);
v___x_3848_ = lean_nat_div(v___x_3846_, v___x_3847_);
lean_dec(v___x_3846_);
v___x_3849_ = lean_array_get_size(v_buckets_x27_3844_);
v___x_3850_ = lean_nat_dec_le(v___x_3848_, v___x_3849_);
lean_dec(v___x_3848_);
if (v___x_3850_ == 0)
{
lean_object* v_val_3851_; lean_object* v___x_3853_; 
v_val_3851_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__2_spec__4___redArg(v_buckets_x27_3844_);
if (v_isShared_3825_ == 0)
{
lean_ctor_set(v___x_3824_, 1, v_val_3851_);
lean_ctor_set(v___x_3824_, 0, v_size_x27_3842_);
v___x_3853_ = v___x_3824_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v_size_x27_3842_);
lean_ctor_set(v_reuseFailAlloc_3854_, 1, v_val_3851_);
v___x_3853_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
return v___x_3853_;
}
}
else
{
lean_object* v___x_3856_; 
if (v_isShared_3825_ == 0)
{
lean_ctor_set(v___x_3824_, 1, v_buckets_x27_3844_);
lean_ctor_set(v___x_3824_, 0, v_size_x27_3842_);
v___x_3856_ = v___x_3824_;
goto v_reusejp_3855_;
}
else
{
lean_object* v_reuseFailAlloc_3857_; 
v_reuseFailAlloc_3857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3857_, 0, v_size_x27_3842_);
lean_ctor_set(v_reuseFailAlloc_3857_, 1, v_buckets_x27_3844_);
v___x_3856_ = v_reuseFailAlloc_3857_;
goto v_reusejp_3855_;
}
v_reusejp_3855_:
{
return v___x_3856_;
}
}
}
else
{
lean_object* v___x_3858_; lean_object* v_buckets_x27_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3863_; 
lean_inc(v_bkt_3839_);
v___x_3858_ = lean_box(0);
v_buckets_x27_3859_ = lean_array_uset(v_buckets_3822_, v___x_3838_, v___x_3858_);
v___x_3860_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(v_a_3819_, v_b_3820_, v_bkt_3839_);
v___x_3861_ = lean_array_uset(v_buckets_x27_3859_, v___x_3838_, v___x_3860_);
if (v_isShared_3825_ == 0)
{
lean_ctor_set(v___x_3824_, 1, v___x_3861_);
v___x_3863_ = v___x_3824_;
goto v_reusejp_3862_;
}
else
{
lean_object* v_reuseFailAlloc_3864_; 
v_reuseFailAlloc_3864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3864_, 0, v_size_3821_);
lean_ctor_set(v_reuseFailAlloc_3864_, 1, v___x_3861_);
v___x_3863_ = v_reuseFailAlloc_3864_;
goto v_reusejp_3862_;
}
v_reusejp_3862_:
{
return v___x_3863_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(lean_object* v_as_3866_, size_t v_sz_3867_, size_t v_i_3868_, lean_object* v_b_3869_){
_start:
{
uint8_t v___x_3871_; 
v___x_3871_ = lean_usize_dec_lt(v_i_3868_, v_sz_3867_);
if (v___x_3871_ == 0)
{
lean_object* v___x_3872_; 
v___x_3872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3872_, 0, v_b_3869_);
return v___x_3872_;
}
else
{
lean_object* v_snd_3873_; lean_object* v_fst_3874_; lean_object* v___x_3876_; uint8_t v_isShared_3877_; uint8_t v_isSharedCheck_3909_; 
v_snd_3873_ = lean_ctor_get(v_b_3869_, 1);
v_fst_3874_ = lean_ctor_get(v_b_3869_, 0);
v_isSharedCheck_3909_ = !lean_is_exclusive(v_b_3869_);
if (v_isSharedCheck_3909_ == 0)
{
v___x_3876_ = v_b_3869_;
v_isShared_3877_ = v_isSharedCheck_3909_;
goto v_resetjp_3875_;
}
else
{
lean_inc(v_snd_3873_);
lean_inc(v_fst_3874_);
lean_dec(v_b_3869_);
v___x_3876_ = lean_box(0);
v_isShared_3877_ = v_isSharedCheck_3909_;
goto v_resetjp_3875_;
}
v_resetjp_3875_:
{
lean_object* v_array_3878_; lean_object* v_start_3879_; lean_object* v_stop_3880_; uint8_t v___x_3881_; 
v_array_3878_ = lean_ctor_get(v_snd_3873_, 0);
v_start_3879_ = lean_ctor_get(v_snd_3873_, 1);
v_stop_3880_ = lean_ctor_get(v_snd_3873_, 2);
v___x_3881_ = lean_nat_dec_lt(v_start_3879_, v_stop_3880_);
if (v___x_3881_ == 0)
{
lean_object* v___x_3883_; 
if (v_isShared_3877_ == 0)
{
v___x_3883_ = v___x_3876_;
goto v_reusejp_3882_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v_fst_3874_);
lean_ctor_set(v_reuseFailAlloc_3885_, 1, v_snd_3873_);
v___x_3883_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3882_;
}
v_reusejp_3882_:
{
lean_object* v___x_3884_; 
v___x_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3883_);
return v___x_3884_;
}
}
else
{
lean_object* v___x_3887_; uint8_t v_isShared_3888_; uint8_t v_isSharedCheck_3905_; 
lean_inc(v_stop_3880_);
lean_inc(v_start_3879_);
lean_inc_ref(v_array_3878_);
v_isSharedCheck_3905_ = !lean_is_exclusive(v_snd_3873_);
if (v_isSharedCheck_3905_ == 0)
{
lean_object* v_unused_3906_; lean_object* v_unused_3907_; lean_object* v_unused_3908_; 
v_unused_3906_ = lean_ctor_get(v_snd_3873_, 2);
lean_dec(v_unused_3906_);
v_unused_3907_ = lean_ctor_get(v_snd_3873_, 1);
lean_dec(v_unused_3907_);
v_unused_3908_ = lean_ctor_get(v_snd_3873_, 0);
lean_dec(v_unused_3908_);
v___x_3887_ = v_snd_3873_;
v_isShared_3888_ = v_isSharedCheck_3905_;
goto v_resetjp_3886_;
}
else
{
lean_dec(v_snd_3873_);
v___x_3887_ = lean_box(0);
v_isShared_3888_ = v_isSharedCheck_3905_;
goto v_resetjp_3886_;
}
v_resetjp_3886_:
{
lean_object* v_a_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3894_; 
v_a_3889_ = lean_array_uget_borrowed(v_as_3866_, v_i_3868_);
v___x_3890_ = lean_array_fget(v_array_3878_, v_start_3879_);
v___x_3891_ = lean_unsigned_to_nat(1u);
v___x_3892_ = lean_nat_add(v_start_3879_, v___x_3891_);
lean_dec(v_start_3879_);
if (v_isShared_3888_ == 0)
{
lean_ctor_set(v___x_3887_, 1, v___x_3892_);
v___x_3894_ = v___x_3887_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3904_; 
v_reuseFailAlloc_3904_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3904_, 0, v_array_3878_);
lean_ctor_set(v_reuseFailAlloc_3904_, 1, v___x_3892_);
lean_ctor_set(v_reuseFailAlloc_3904_, 2, v_stop_3880_);
v___x_3894_ = v_reuseFailAlloc_3904_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
lean_object* v___x_3895_; lean_object* v___x_3897_; 
v___x_3895_ = l_Lean_LocalDecl_fvarId(v_a_3889_);
lean_inc(v_a_3889_);
if (v_isShared_3877_ == 0)
{
lean_ctor_set(v___x_3876_, 1, v___x_3890_);
lean_ctor_set(v___x_3876_, 0, v_a_3889_);
v___x_3897_ = v___x_3876_;
goto v_reusejp_3896_;
}
else
{
lean_object* v_reuseFailAlloc_3903_; 
v_reuseFailAlloc_3903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3903_, 0, v_a_3889_);
lean_ctor_set(v_reuseFailAlloc_3903_, 1, v___x_3890_);
v___x_3897_ = v_reuseFailAlloc_3903_;
goto v_reusejp_3896_;
}
v_reusejp_3896_:
{
lean_object* v___x_3898_; lean_object* v___x_3899_; size_t v___x_3900_; size_t v___x_3901_; 
v___x_3898_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(v_fst_3874_, v___x_3895_, v___x_3897_);
v___x_3899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3899_, 0, v___x_3898_);
lean_ctor_set(v___x_3899_, 1, v___x_3894_);
v___x_3900_ = ((size_t)1ULL);
v___x_3901_ = lean_usize_add(v_i_3868_, v___x_3900_);
v_i_3868_ = v___x_3901_;
v_b_3869_ = v___x_3899_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg___boxed(lean_object* v_as_3910_, lean_object* v_sz_3911_, lean_object* v_i_3912_, lean_object* v_b_3913_, lean_object* v___y_3914_){
_start:
{
size_t v_sz_boxed_3915_; size_t v_i_boxed_3916_; lean_object* v_res_3917_; 
v_sz_boxed_3915_ = lean_unbox_usize(v_sz_3911_);
lean_dec(v_sz_3911_);
v_i_boxed_3916_ = lean_unbox_usize(v_i_3912_);
lean_dec(v_i_3912_);
v_res_3917_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_as_3910_, v_sz_boxed_3915_, v_i_boxed_3916_, v_b_3913_);
lean_dec_ref(v_as_3910_);
return v_res_3917_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2(void){
_start:
{
lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v___x_3920_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__1));
v___x_3921_ = lean_unsigned_to_nat(2u);
v___x_3922_ = lean_unsigned_to_nat(372u);
v___x_3923_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0));
v___x_3924_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3925_ = l_mkPanicMessageWithDecl(v___x_3924_, v___x_3923_, v___x_3922_, v___x_3921_, v___x_3920_);
return v___x_3925_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4(void){
_start:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; 
v___x_3927_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__3));
v___x_3928_ = lean_unsigned_to_nat(2u);
v___x_3929_ = lean_unsigned_to_nat(373u);
v___x_3930_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__0));
v___x_3931_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_3932_ = l_mkPanicMessageWithDecl(v___x_3931_, v___x_3930_, v___x_3929_, v___x_3928_, v___x_3927_);
return v___x_3932_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5(void){
_start:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; 
v___x_3933_ = lean_box(0);
v___x_3934_ = lean_unsigned_to_nat(16u);
v___x_3935_ = lean_mk_array(v___x_3934_, v___x_3933_);
return v___x_3935_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6(void){
_start:
{
lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; 
v___x_3936_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__5);
v___x_3937_ = lean_unsigned_to_nat(0u);
v___x_3938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3938_, 0, v___x_3937_);
lean_ctor_set(v___x_3938_, 1, v___x_3936_);
return v___x_3938_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8(void){
_start:
{
lean_object* v___x_3940_; lean_object* v___x_3941_; 
v___x_3940_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__7));
v___x_3941_ = l_Lean_stringToMessageData(v___x_3940_);
return v___x_3941_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10(void){
_start:
{
lean_object* v___x_3943_; lean_object* v___x_3944_; 
v___x_3943_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__9));
v___x_3944_ = l_Lean_stringToMessageData(v___x_3943_);
return v___x_3944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(lean_object* v_sortedDecls_3945_, lean_object* v_sortedArgs_3946_, lean_object* v_toSortDecls_3947_, lean_object* v_toSortArgs_3948_, lean_object* v_a_3949_, lean_object* v_a_3950_){
_start:
{
lean_object* v___y_3953_; lean_object* v___y_3972_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v___y_3975_; lean_object* v_snd_3976_; lean_object* v___x_3978_; lean_object* v___x_3979_; uint8_t v___x_3980_; 
v___x_3978_ = lean_array_get_size(v_sortedDecls_3945_);
v___x_3979_ = lean_array_get_size(v_sortedArgs_3946_);
v___x_3980_ = lean_nat_dec_eq(v___x_3978_, v___x_3979_);
if (v___x_3980_ == 0)
{
lean_object* v___x_3981_; lean_object* v___x_3982_; 
lean_dec_ref(v_toSortArgs_3948_);
lean_dec_ref(v_sortedArgs_3946_);
lean_dec_ref(v_sortedDecls_3945_);
v___x_3981_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__2);
v___x_3982_ = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(v___x_3981_, v_a_3949_, v_a_3950_);
return v___x_3982_;
}
else
{
lean_object* v___x_3983_; lean_object* v___x_3984_; uint8_t v___x_3985_; 
v___x_3983_ = lean_array_get_size(v_toSortDecls_3947_);
v___x_3984_ = lean_array_get_size(v_toSortArgs_3948_);
v___x_3985_ = lean_nat_dec_eq(v___x_3983_, v___x_3984_);
if (v___x_3985_ == 0)
{
lean_object* v___x_3986_; lean_object* v___x_3987_; 
lean_dec_ref(v_toSortArgs_3948_);
lean_dec_ref(v_sortedArgs_3946_);
lean_dec_ref(v_sortedDecls_3945_);
v___x_3986_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__4);
v___x_3987_ = l_panic___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__1(v___x_3986_, v_a_3949_, v_a_3950_);
return v___x_3987_;
}
else
{
lean_object* v___x_3988_; uint8_t v___x_3989_; 
v___x_3988_ = lean_unsigned_to_nat(0u);
v___x_3989_ = lean_nat_dec_eq(v___x_3983_, v___x_3988_);
if (v___x_3989_ == 0)
{
lean_object* v_toCold_3990_; lean_object* v_options_3991_; lean_object* v_inheritedTraceOptions_3992_; uint8_t v_hasTrace_3993_; lean_object* v___x_3994_; lean_object* v_cls_3995_; lean_object* v___y_3997_; lean_object* v___y_3998_; 
v_toCold_3990_ = lean_ctor_get(v_a_3949_, 0);
v_options_3991_ = lean_ctor_get(v_toCold_3990_, 2);
v_inheritedTraceOptions_3992_ = lean_ctor_get(v_toCold_3990_, 11);
v_hasTrace_3993_ = lean_ctor_get_uint8(v_options_3991_, sizeof(void*)*1);
v___x_3994_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v_cls_3995_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
if (v_hasTrace_3993_ == 0)
{
v___y_3997_ = v_a_3949_;
v___y_3998_ = v_a_3950_;
goto v___jp_3996_;
}
else
{
lean_object* v___x_4099_; uint8_t v___x_4100_; 
v___x_4099_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13);
v___x_4100_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3992_, v_options_3991_, v___x_4099_);
if (v___x_4100_ == 0)
{
v___y_3997_ = v_a_3949_;
v___y_3998_ = v_a_3950_;
goto v___jp_3996_;
}
else
{
lean_object* v___x_4101_; lean_object* v___x_4102_; 
v___x_4101_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__10);
v___x_4102_ = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__6(v_cls_3995_, v___x_4101_, v_a_3949_, v_a_3950_);
if (lean_ptr_tag(v___x_4102_) == 0)
{
lean_dec_ref_known(v___x_4102_, 1);
v___y_3997_ = v_a_3949_;
v___y_3998_ = v_a_3950_;
goto v___jp_3996_;
}
else
{
lean_object* v_a_4103_; lean_object* v___x_4105_; uint8_t v_isShared_4106_; uint8_t v_isSharedCheck_4110_; 
lean_dec_ref(v_toSortArgs_3948_);
lean_dec_ref(v_sortedArgs_3946_);
lean_dec_ref(v_sortedDecls_3945_);
v_a_4103_ = lean_ctor_get(v___x_4102_, 0);
v_isSharedCheck_4110_ = !lean_is_exclusive(v___x_4102_);
if (v_isSharedCheck_4110_ == 0)
{
v___x_4105_ = v___x_4102_;
v_isShared_4106_ = v_isSharedCheck_4110_;
goto v_resetjp_4104_;
}
else
{
lean_inc(v_a_4103_);
lean_dec(v___x_4102_);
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
v___jp_3996_:
{
lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; size_t v_sz_4002_; size_t v___x_4003_; lean_object* v___x_4004_; 
v___x_3999_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__6);
v___x_4000_ = l_Array_toSubarray___redArg(v_sortedArgs_3946_, v___x_3988_, v___x_3979_);
v___x_4001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4001_, 0, v___x_3999_);
lean_ctor_set(v___x_4001_, 1, v___x_4000_);
v_sz_4002_ = lean_array_size(v_sortedDecls_3945_);
v___x_4003_ = ((size_t)0ULL);
v___x_4004_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_sortedDecls_3945_, v_sz_4002_, v___x_4003_, v___x_4001_);
if (lean_ptr_tag(v___x_4004_) == 0)
{
lean_object* v_a_4005_; lean_object* v_fst_4006_; lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4089_; 
v_a_4005_ = lean_ctor_get(v___x_4004_, 0);
lean_inc(v_a_4005_);
lean_dec_ref_known(v___x_4004_, 1);
v_fst_4006_ = lean_ctor_get(v_a_4005_, 0);
v_isSharedCheck_4089_ = !lean_is_exclusive(v_a_4005_);
if (v_isSharedCheck_4089_ == 0)
{
lean_object* v_unused_4090_; 
v_unused_4090_ = lean_ctor_get(v_a_4005_, 1);
lean_dec(v_unused_4090_);
v___x_4008_ = v_a_4005_;
v_isShared_4009_ = v_isSharedCheck_4089_;
goto v_resetjp_4007_;
}
else
{
lean_inc(v_fst_4006_);
lean_dec(v_a_4005_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4089_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
lean_object* v___x_4010_; lean_object* v___x_4012_; 
v___x_4010_ = l_Array_toSubarray___redArg(v_toSortArgs_3948_, v___x_3988_, v___x_3984_);
if (v_isShared_4009_ == 0)
{
lean_ctor_set(v___x_4008_, 1, v___x_4010_);
v___x_4012_ = v___x_4008_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4088_; 
v_reuseFailAlloc_4088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4088_, 0, v_fst_4006_);
lean_ctor_set(v_reuseFailAlloc_4088_, 1, v___x_4010_);
v___x_4012_ = v_reuseFailAlloc_4088_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
size_t v_sz_4013_; lean_object* v___x_4014_; 
v_sz_4013_ = lean_array_size(v_toSortDecls_3947_);
v___x_4014_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_toSortDecls_3947_, v_sz_4013_, v___x_4003_, v___x_4012_);
if (lean_ptr_tag(v___x_4014_) == 0)
{
lean_object* v_a_4015_; lean_object* v_fst_4016_; lean_object* v_size_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
v_a_4015_ = lean_ctor_get(v___x_4014_, 0);
lean_inc(v_a_4015_);
lean_dec_ref_known(v___x_4014_, 1);
v_fst_4016_ = lean_ctor_get(v_a_4015_, 0);
lean_inc_n(v_fst_4016_, 2);
lean_dec(v_a_4015_);
v_size_4017_ = lean_ctor_get(v_fst_4016_, 0);
v___x_4018_ = lean_mk_empty_array_with_capacity(v_size_4017_);
lean_inc_ref(v___x_4018_);
v___x_4019_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4019_, 0, v___x_3994_);
lean_ctor_set(v___x_4019_, 1, v___x_3994_);
lean_ctor_set(v___x_4019_, 2, v___x_4018_);
lean_ctor_set(v___x_4019_, 3, v___x_4018_);
v___x_4020_ = lean_box(0);
v___x_4021_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(v_fst_4016_, v_sortedDecls_3945_, v_sz_4002_, v___x_4003_, v___x_4020_, v___x_4019_, v___y_3997_, v___y_3998_);
lean_dec_ref(v_sortedDecls_3945_);
if (lean_ptr_tag(v___x_4021_) == 0)
{
lean_object* v_a_4022_; lean_object* v_snd_4023_; lean_object* v___x_4024_; 
v_a_4022_ = lean_ctor_get(v___x_4021_, 0);
lean_inc(v_a_4022_);
lean_dec_ref_known(v___x_4021_, 1);
v_snd_4023_ = lean_ctor_get(v_a_4022_, 1);
lean_inc(v_snd_4023_);
lean_dec(v_a_4022_);
v___x_4024_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__3(v_fst_4016_, v_toSortDecls_3947_, v_sz_4013_, v___x_4003_, v___x_4020_, v_snd_4023_, v___y_3997_, v___y_3998_);
if (lean_ptr_tag(v___x_4024_) == 0)
{
lean_object* v_a_4025_; lean_object* v_snd_4026_; lean_object* v___x_4028_; uint8_t v_isShared_4029_; uint8_t v_isSharedCheck_4062_; 
v_a_4025_ = lean_ctor_get(v___x_4024_, 0);
lean_inc(v_a_4025_);
lean_dec_ref_known(v___x_4024_, 1);
v_snd_4026_ = lean_ctor_get(v_a_4025_, 1);
v_isSharedCheck_4062_ = !lean_is_exclusive(v_a_4025_);
if (v_isSharedCheck_4062_ == 0)
{
lean_object* v_unused_4063_; 
v_unused_4063_ = lean_ctor_get(v_a_4025_, 0);
lean_dec(v_unused_4063_);
v___x_4028_ = v_a_4025_;
v_isShared_4029_ = v_isSharedCheck_4062_;
goto v_resetjp_4027_;
}
else
{
lean_inc(v_snd_4026_);
lean_dec(v_a_4025_);
v___x_4028_ = lean_box(0);
v_isShared_4029_ = v_isSharedCheck_4062_;
goto v_resetjp_4027_;
}
v_resetjp_4027_:
{
lean_object* v_toCold_4030_; lean_object* v_options_4031_; lean_object* v_newDecls_4032_; lean_object* v_newArgs_4033_; lean_object* v_inheritedTraceOptions_4034_; uint8_t v_hasTrace_4035_; lean_object* v___f_4036_; 
v_toCold_4030_ = lean_ctor_get(v___y_3997_, 0);
v_options_4031_ = lean_ctor_get(v_toCold_4030_, 2);
v_newDecls_4032_ = lean_ctor_get(v_snd_4026_, 2);
v_newArgs_4033_ = lean_ctor_get(v_snd_4026_, 3);
v_inheritedTraceOptions_4034_ = lean_ctor_get(v_toCold_4030_, 11);
v_hasTrace_4035_ = lean_ctor_get_uint8(v_options_4031_, sizeof(void*)*1);
lean_inc_ref(v_newArgs_4033_);
lean_inc_ref(v_newDecls_4032_);
v___f_4036_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0___boxed), 7, 2);
lean_closure_set(v___f_4036_, 0, v_newDecls_4032_);
lean_closure_set(v___f_4036_, 1, v_newArgs_4033_);
if (v_hasTrace_4035_ == 0)
{
lean_del_object(v___x_4028_);
v___y_3972_ = v___x_4020_;
v___y_3973_ = v___f_4036_;
v___y_3974_ = v___y_3997_;
v___y_3975_ = v___y_3998_;
v_snd_3976_ = v_snd_4026_;
goto v___jp_3971_;
}
else
{
lean_object* v___x_4037_; uint8_t v___x_4038_; 
v___x_4037_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__13);
v___x_4038_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4034_, v_options_4031_, v___x_4037_);
if (v___x_4038_ == 0)
{
lean_del_object(v___x_4028_);
v___y_3972_ = v___x_4020_;
v___y_3973_ = v___f_4036_;
v___y_3974_ = v___y_3997_;
v___y_3975_ = v___y_3998_;
v_snd_3976_ = v_snd_4026_;
goto v___jp_3971_;
}
else
{
lean_object* v___x_4039_; size_t v_sz_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4047_; 
lean_inc_ref(v_newArgs_4033_);
lean_inc_ref_n(v_newDecls_4032_, 2);
lean_dec_ref(v___f_4036_);
v___x_4039_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8, &l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8_once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___closed__8);
v_sz_4040_ = lean_array_size(v_newDecls_4032_);
v___x_4041_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__4(v_sz_4040_, v___x_4003_, v_newDecls_4032_);
v___x_4042_ = lean_array_to_list(v___x_4041_);
v___x_4043_ = lean_box(0);
v___x_4044_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__5(v___x_4042_, v___x_4043_);
v___x_4045_ = l_Lean_MessageData_ofList(v___x_4044_);
if (v_isShared_4029_ == 0)
{
lean_ctor_set_tag(v___x_4028_, 8);
lean_ctor_set(v___x_4028_, 1, v___x_4045_);
lean_ctor_set(v___x_4028_, 0, v___x_4039_);
v___x_4047_ = v___x_4028_;
goto v_reusejp_4046_;
}
else
{
lean_object* v_reuseFailAlloc_4061_; 
v_reuseFailAlloc_4061_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4061_, 0, v___x_4039_);
lean_ctor_set(v_reuseFailAlloc_4061_, 1, v___x_4045_);
v___x_4047_ = v_reuseFailAlloc_4061_;
goto v_reusejp_4046_;
}
v_reusejp_4046_:
{
lean_object* v___x_4048_; 
v___x_4048_ = l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6(v_cls_3995_, v___x_4047_, v_snd_4026_, v___y_3997_, v___y_3998_);
if (lean_ptr_tag(v___x_4048_) == 0)
{
lean_object* v_a_4049_; lean_object* v_fst_4050_; lean_object* v_snd_4051_; lean_object* v___x_4052_; 
v_a_4049_ = lean_ctor_get(v___x_4048_, 0);
lean_inc(v_a_4049_);
lean_dec_ref_known(v___x_4048_, 1);
v_fst_4050_ = lean_ctor_get(v_a_4049_, 0);
lean_inc(v_fst_4050_);
v_snd_4051_ = lean_ctor_get(v_a_4049_, 1);
lean_inc(v_snd_4051_);
lean_dec(v_a_4049_);
v___x_4052_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___lam__0(v_newDecls_4032_, v_newArgs_4033_, v_fst_4050_, v_snd_4051_, v___y_3997_, v___y_3998_);
v___y_3953_ = v___x_4052_;
goto v___jp_3952_;
}
else
{
lean_object* v_a_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
lean_dec_ref(v_newArgs_4033_);
lean_dec_ref(v_newDecls_4032_);
v_a_4053_ = lean_ctor_get(v___x_4048_, 0);
v_isSharedCheck_4060_ = !lean_is_exclusive(v___x_4048_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4055_ = v___x_4048_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_a_4053_);
lean_dec(v___x_4048_);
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
}
}
else
{
lean_object* v_a_4064_; lean_object* v___x_4066_; uint8_t v_isShared_4067_; uint8_t v_isSharedCheck_4071_; 
v_a_4064_ = lean_ctor_get(v___x_4024_, 0);
v_isSharedCheck_4071_ = !lean_is_exclusive(v___x_4024_);
if (v_isSharedCheck_4071_ == 0)
{
v___x_4066_ = v___x_4024_;
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
else
{
lean_inc(v_a_4064_);
lean_dec(v___x_4024_);
v___x_4066_ = lean_box(0);
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
v_resetjp_4065_:
{
lean_object* v___x_4069_; 
if (v_isShared_4067_ == 0)
{
v___x_4069_ = v___x_4066_;
goto v_reusejp_4068_;
}
else
{
lean_object* v_reuseFailAlloc_4070_; 
v_reuseFailAlloc_4070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4070_, 0, v_a_4064_);
v___x_4069_ = v_reuseFailAlloc_4070_;
goto v_reusejp_4068_;
}
v_reusejp_4068_:
{
return v___x_4069_;
}
}
}
}
else
{
lean_object* v_a_4072_; lean_object* v___x_4074_; uint8_t v_isShared_4075_; uint8_t v_isSharedCheck_4079_; 
lean_dec(v_fst_4016_);
v_a_4072_ = lean_ctor_get(v___x_4021_, 0);
v_isSharedCheck_4079_ = !lean_is_exclusive(v___x_4021_);
if (v_isSharedCheck_4079_ == 0)
{
v___x_4074_ = v___x_4021_;
v_isShared_4075_ = v_isSharedCheck_4079_;
goto v_resetjp_4073_;
}
else
{
lean_inc(v_a_4072_);
lean_dec(v___x_4021_);
v___x_4074_ = lean_box(0);
v_isShared_4075_ = v_isSharedCheck_4079_;
goto v_resetjp_4073_;
}
v_resetjp_4073_:
{
lean_object* v___x_4077_; 
if (v_isShared_4075_ == 0)
{
v___x_4077_ = v___x_4074_;
goto v_reusejp_4076_;
}
else
{
lean_object* v_reuseFailAlloc_4078_; 
v_reuseFailAlloc_4078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4078_, 0, v_a_4072_);
v___x_4077_ = v_reuseFailAlloc_4078_;
goto v_reusejp_4076_;
}
v_reusejp_4076_:
{
return v___x_4077_;
}
}
}
}
else
{
lean_object* v_a_4080_; lean_object* v___x_4082_; uint8_t v_isShared_4083_; uint8_t v_isSharedCheck_4087_; 
lean_dec_ref(v_sortedDecls_3945_);
v_a_4080_ = lean_ctor_get(v___x_4014_, 0);
v_isSharedCheck_4087_ = !lean_is_exclusive(v___x_4014_);
if (v_isSharedCheck_4087_ == 0)
{
v___x_4082_ = v___x_4014_;
v_isShared_4083_ = v_isSharedCheck_4087_;
goto v_resetjp_4081_;
}
else
{
lean_inc(v_a_4080_);
lean_dec(v___x_4014_);
v___x_4082_ = lean_box(0);
v_isShared_4083_ = v_isSharedCheck_4087_;
goto v_resetjp_4081_;
}
v_resetjp_4081_:
{
lean_object* v___x_4085_; 
if (v_isShared_4083_ == 0)
{
v___x_4085_ = v___x_4082_;
goto v_reusejp_4084_;
}
else
{
lean_object* v_reuseFailAlloc_4086_; 
v_reuseFailAlloc_4086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4086_, 0, v_a_4080_);
v___x_4085_ = v_reuseFailAlloc_4086_;
goto v_reusejp_4084_;
}
v_reusejp_4084_:
{
return v___x_4085_;
}
}
}
}
}
}
else
{
lean_object* v_a_4091_; lean_object* v___x_4093_; uint8_t v_isShared_4094_; uint8_t v_isSharedCheck_4098_; 
lean_dec_ref(v_toSortArgs_3948_);
lean_dec_ref(v_sortedDecls_3945_);
v_a_4091_ = lean_ctor_get(v___x_4004_, 0);
v_isSharedCheck_4098_ = !lean_is_exclusive(v___x_4004_);
if (v_isSharedCheck_4098_ == 0)
{
v___x_4093_ = v___x_4004_;
v_isShared_4094_ = v_isSharedCheck_4098_;
goto v_resetjp_4092_;
}
else
{
lean_inc(v_a_4091_);
lean_dec(v___x_4004_);
v___x_4093_ = lean_box(0);
v_isShared_4094_ = v_isSharedCheck_4098_;
goto v_resetjp_4092_;
}
v_resetjp_4092_:
{
lean_object* v___x_4096_; 
if (v_isShared_4094_ == 0)
{
v___x_4096_ = v___x_4093_;
goto v_reusejp_4095_;
}
else
{
lean_object* v_reuseFailAlloc_4097_; 
v_reuseFailAlloc_4097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4097_, 0, v_a_4091_);
v___x_4096_ = v_reuseFailAlloc_4097_;
goto v_reusejp_4095_;
}
v_reusejp_4095_:
{
return v___x_4096_;
}
}
}
}
}
else
{
lean_object* v___x_4111_; lean_object* v___x_4112_; 
lean_dec_ref(v_toSortArgs_3948_);
v___x_4111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4111_, 0, v_sortedDecls_3945_);
lean_ctor_set(v___x_4111_, 1, v_sortedArgs_3946_);
v___x_4112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4112_, 0, v___x_4111_);
return v___x_4112_;
}
}
}
v___jp_3952_:
{
if (lean_ptr_tag(v___y_3953_) == 0)
{
lean_object* v_a_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3962_; 
v_a_3954_ = lean_ctor_get(v___y_3953_, 0);
v_isSharedCheck_3962_ = !lean_is_exclusive(v___y_3953_);
if (v_isSharedCheck_3962_ == 0)
{
v___x_3956_ = v___y_3953_;
v_isShared_3957_ = v_isSharedCheck_3962_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_a_3954_);
lean_dec(v___y_3953_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3962_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v_fst_3958_; lean_object* v___x_3960_; 
v_fst_3958_ = lean_ctor_get(v_a_3954_, 0);
lean_inc(v_fst_3958_);
lean_dec(v_a_3954_);
if (v_isShared_3957_ == 0)
{
lean_ctor_set(v___x_3956_, 0, v_fst_3958_);
v___x_3960_ = v___x_3956_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3961_; 
v_reuseFailAlloc_3961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3961_, 0, v_fst_3958_);
v___x_3960_ = v_reuseFailAlloc_3961_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
return v___x_3960_;
}
}
}
else
{
lean_object* v_a_3963_; lean_object* v___x_3965_; uint8_t v_isShared_3966_; uint8_t v_isSharedCheck_3970_; 
v_a_3963_ = lean_ctor_get(v___y_3953_, 0);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___y_3953_);
if (v_isSharedCheck_3970_ == 0)
{
v___x_3965_ = v___y_3953_;
v_isShared_3966_ = v_isSharedCheck_3970_;
goto v_resetjp_3964_;
}
else
{
lean_inc(v_a_3963_);
lean_dec(v___y_3953_);
v___x_3965_ = lean_box(0);
v_isShared_3966_ = v_isSharedCheck_3970_;
goto v_resetjp_3964_;
}
v_resetjp_3964_:
{
lean_object* v___x_3968_; 
if (v_isShared_3966_ == 0)
{
v___x_3968_ = v___x_3965_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v_a_3963_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
}
}
v___jp_3971_:
{
lean_object* v___x_3977_; 
lean_inc(v___y_3975_);
lean_inc_ref(v___y_3974_);
v___x_3977_ = lean_apply_5(v___y_3973_, v___y_3972_, v_snd_3976_, v___y_3974_, v___y_3975_, lean_box(0));
v___y_3953_ = v___x_3977_;
goto v___jp_3952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls___boxed(lean_object* v_sortedDecls_4113_, lean_object* v_sortedArgs_4114_, lean_object* v_toSortDecls_4115_, lean_object* v_toSortArgs_4116_, lean_object* v_a_4117_, lean_object* v_a_4118_, lean_object* v_a_4119_){
_start:
{
lean_object* v_res_4120_; 
v_res_4120_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(v_sortedDecls_4113_, v_sortedArgs_4114_, v_toSortDecls_4115_, v_toSortArgs_4116_, v_a_4117_, v_a_4118_);
lean_dec(v_a_4118_);
lean_dec_ref(v_a_4117_);
lean_dec_ref(v_toSortDecls_4115_);
return v_res_4120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0(lean_object* v_00_u03b2_4121_, lean_object* v_m_4122_, lean_object* v_a_4123_, lean_object* v_b_4124_){
_start:
{
lean_object* v___x_4125_; 
v___x_4125_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0___redArg(v_m_4122_, v_a_4123_, v_b_4124_);
return v___x_4125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2(lean_object* v_as_4126_, size_t v_sz_4127_, size_t v_i_4128_, lean_object* v_b_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_){
_start:
{
lean_object* v___x_4133_; 
v___x_4133_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___redArg(v_as_4126_, v_sz_4127_, v_i_4128_, v_b_4129_);
return v___x_4133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2___boxed(lean_object* v_as_4134_, lean_object* v_sz_4135_, lean_object* v_i_4136_, lean_object* v_b_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_){
_start:
{
size_t v_sz_boxed_4141_; size_t v_i_boxed_4142_; lean_object* v_res_4143_; 
v_sz_boxed_4141_ = lean_unbox_usize(v_sz_4135_);
lean_dec(v_sz_4135_);
v_i_boxed_4142_ = lean_unbox_usize(v_i_4136_);
lean_dec(v_i_4136_);
v_res_4143_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__2(v_as_4134_, v_sz_boxed_4141_, v_i_boxed_4142_, v_b_4137_, v___y_4138_, v___y_4139_);
lean_dec(v___y_4139_);
lean_dec_ref(v___y_4138_);
lean_dec_ref(v_as_4134_);
return v_res_4143_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0(lean_object* v_00_u03b2_4144_, lean_object* v_a_4145_, lean_object* v_b_4146_, lean_object* v_x_4147_){
_start:
{
lean_object* v___x_4148_; 
v___x_4148_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_spec__0_spec__0___redArg(v_a_4145_, v_b_4146_, v_x_4147_);
return v___x_4148_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(lean_object* v_msg_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_){
_start:
{
lean_object* v___f_4156_; lean_object* v___x_1475__overap_4157_; lean_object* v___x_4158_; 
v___f_4156_ = ((lean_object*)(l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___closed__0));
v___x_1475__overap_4157_ = lean_panic_fn_borrowed(v___f_4156_, v_msg_4150_);
lean_inc(v___y_4154_);
lean_inc_ref(v___y_4153_);
lean_inc(v___y_4152_);
lean_inc_ref(v___y_4151_);
v___x_4158_ = lean_apply_5(v___x_1475__overap_4157_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, lean_box(0));
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1___boxed(lean_object* v_msg_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_){
_start:
{
lean_object* v_res_4165_; 
v_res_4165_ = l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(v_msg_4159_, v___y_4160_, v___y_4161_, v___y_4162_, v___y_4163_);
lean_dec(v___y_4163_);
lean_dec_ref(v___y_4162_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
return v_res_4165_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(lean_object* v_as_4166_, size_t v_i_4167_, size_t v_stop_4168_){
_start:
{
uint8_t v___x_4173_; 
v___x_4173_ = lean_usize_dec_eq(v_i_4167_, v_stop_4168_);
if (v___x_4173_ == 0)
{
lean_object* v___x_4174_; 
v___x_4174_ = lean_array_uget_borrowed(v_as_4166_, v_i_4167_);
if (!lean_is_scalar(v___x_4174_))
{
lean_object* v_val_4175_; uint8_t v___x_4176_; 
v_val_4175_ = lean_ctor_get(v___x_4174_, 0);
v___x_4176_ = l_Lean_LocalDecl_isLet(v_val_4175_, v___x_4173_);
if (v___x_4176_ == 0)
{
goto v___jp_4169_;
}
else
{
return v___x_4176_;
}
}
else
{
goto v___jp_4169_;
}
}
else
{
uint8_t v___x_4177_; 
v___x_4177_ = 0;
return v___x_4177_;
}
v___jp_4169_:
{
size_t v___x_4170_; size_t v___x_4171_; 
v___x_4170_ = ((size_t)1ULL);
v___x_4171_ = lean_usize_add(v_i_4167_, v___x_4170_);
v_i_4167_ = v___x_4171_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1___boxed(lean_object* v_as_4178_, lean_object* v_i_4179_, lean_object* v_stop_4180_){
_start:
{
size_t v_i_boxed_4181_; size_t v_stop_boxed_4182_; uint8_t v_res_4183_; lean_object* v_r_4184_; 
v_i_boxed_4181_ = lean_unbox_usize(v_i_4179_);
lean_dec(v_i_4179_);
v_stop_boxed_4182_ = lean_unbox_usize(v_stop_4180_);
lean_dec(v_stop_4180_);
v_res_4183_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(v_as_4178_, v_i_boxed_4181_, v_stop_boxed_4182_);
lean_dec_ref(v_as_4178_);
v_r_4184_ = lean_box(v_res_4183_);
return v_r_4184_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(lean_object* v_x_4185_){
_start:
{
if (lean_ptr_tag(v_x_4185_) == 0)
{
lean_object* v_cs_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
v_cs_4186_ = lean_ctor_get(v_x_4185_, 0);
v___x_4187_ = lean_unsigned_to_nat(0u);
v___x_4188_ = lean_array_get_size(v_cs_4186_);
v___x_4189_ = lean_nat_dec_lt(v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
return v___x_4189_;
}
else
{
size_t v___x_4190_; size_t v___x_4191_; uint8_t v___x_4192_; 
v___x_4190_ = ((size_t)0ULL);
v___x_4191_ = lean_usize_of_nat(v___x_4188_);
v___x_4192_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(v_cs_4186_, v___x_4190_, v___x_4191_);
return v___x_4192_;
}
}
else
{
lean_object* v_vs_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; uint8_t v___x_4196_; 
v_vs_4193_ = lean_ctor_get(v_x_4185_, 0);
v___x_4194_ = lean_unsigned_to_nat(0u);
v___x_4195_ = lean_array_get_size(v_vs_4193_);
v___x_4196_ = lean_nat_dec_lt(v___x_4194_, v___x_4195_);
if (v___x_4196_ == 0)
{
return v___x_4196_;
}
else
{
size_t v___x_4197_; size_t v___x_4198_; uint8_t v___x_4199_; 
v___x_4197_ = ((size_t)0ULL);
v___x_4198_ = lean_usize_of_nat(v___x_4195_);
v___x_4199_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(v_vs_4193_, v___x_4197_, v___x_4198_);
return v___x_4199_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(lean_object* v_as_4200_, size_t v_i_4201_, size_t v_stop_4202_){
_start:
{
uint8_t v___x_4203_; 
v___x_4203_ = lean_usize_dec_eq(v_i_4201_, v_stop_4202_);
if (v___x_4203_ == 0)
{
lean_object* v___x_4204_; uint8_t v___x_4205_; 
v___x_4204_ = lean_array_uget_borrowed(v_as_4200_, v_i_4201_);
v___x_4205_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(v___x_4204_);
if (v___x_4205_ == 0)
{
size_t v___x_4206_; size_t v___x_4207_; 
v___x_4206_ = ((size_t)1ULL);
v___x_4207_ = lean_usize_add(v_i_4201_, v___x_4206_);
v_i_4201_ = v___x_4207_;
goto _start;
}
else
{
return v___x_4205_;
}
}
else
{
uint8_t v___x_4209_; 
v___x_4209_ = 0;
return v___x_4209_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2___boxed(lean_object* v_as_4210_, lean_object* v_i_4211_, lean_object* v_stop_4212_){
_start:
{
size_t v_i_boxed_4213_; size_t v_stop_boxed_4214_; uint8_t v_res_4215_; lean_object* v_r_4216_; 
v_i_boxed_4213_ = lean_unbox_usize(v_i_4211_);
lean_dec(v_i_4211_);
v_stop_boxed_4214_ = lean_unbox_usize(v_stop_4212_);
lean_dec(v_stop_4212_);
v_res_4215_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0_spec__2(v_as_4210_, v_i_boxed_4213_, v_stop_boxed_4214_);
lean_dec_ref(v_as_4210_);
v_r_4216_ = lean_box(v_res_4215_);
return v_r_4216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0___boxed(lean_object* v_x_4217_){
_start:
{
uint8_t v_res_4218_; lean_object* v_r_4219_; 
v_res_4218_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(v_x_4217_);
lean_dec_ref(v_x_4217_);
v_r_4219_ = lean_box(v_res_4218_);
return v_r_4219_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(lean_object* v_t_4220_){
_start:
{
lean_object* v_root_4221_; lean_object* v_tail_4222_; uint8_t v___x_4223_; 
v_root_4221_ = lean_ctor_get(v_t_4220_, 0);
v_tail_4222_ = lean_ctor_get(v_t_4220_, 1);
v___x_4223_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__0(v_root_4221_);
if (v___x_4223_ == 0)
{
lean_object* v___x_4224_; lean_object* v___x_4225_; uint8_t v___x_4226_; 
v___x_4224_ = lean_unsigned_to_nat(0u);
v___x_4225_ = lean_array_get_size(v_tail_4222_);
v___x_4226_ = lean_nat_dec_lt(v___x_4224_, v___x_4225_);
if (v___x_4226_ == 0)
{
return v___x_4226_;
}
else
{
size_t v___x_4227_; size_t v___x_4228_; uint8_t v___x_4229_; 
v___x_4227_ = ((size_t)0ULL);
v___x_4228_ = lean_usize_of_nat(v___x_4225_);
v___x_4229_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0_spec__1(v_tail_4222_, v___x_4227_, v___x_4228_);
return v___x_4229_;
}
}
else
{
return v___x_4223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0___boxed(lean_object* v_t_4230_){
_start:
{
uint8_t v_res_4231_; lean_object* v_r_4232_; 
v_res_4231_ = l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(v_t_4230_);
lean_dec_ref(v_t_4230_);
v_r_4232_ = lean_box(v_res_4231_);
return v_r_4232_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__0(void){
_start:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; 
v___x_4233_ = lean_box(0);
v___x_4234_ = lean_unsigned_to_nat(16u);
v___x_4235_ = lean_mk_array(v___x_4234_, v___x_4233_);
return v___x_4235_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__1(void){
_start:
{
lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; 
v___x_4236_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__0, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__0_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__0);
v___x_4237_ = lean_unsigned_to_nat(0u);
v___x_4238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4238_, 0, v___x_4237_);
lean_ctor_set(v___x_4238_, 1, v___x_4236_);
return v___x_4238_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__3(void){
_start:
{
lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; 
v___x_4241_ = lean_unsigned_to_nat(1u);
v___x_4242_ = ((lean_object*)(l_Lean_Meta_Closure_mkValueTypeClosure___closed__2));
v___x_4243_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__1, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__1_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__1);
v___x_4244_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4244_, 0, v___x_4243_);
lean_ctor_set(v___x_4244_, 1, v___x_4243_);
lean_ctor_set(v___x_4244_, 2, v___x_4242_);
lean_ctor_set(v___x_4244_, 3, v___x_4241_);
lean_ctor_set(v___x_4244_, 4, v___x_4242_);
lean_ctor_set(v___x_4244_, 5, v___x_4242_);
lean_ctor_set(v___x_4244_, 6, v___x_4242_);
lean_ctor_set(v___x_4244_, 7, v___x_4242_);
lean_ctor_set(v___x_4244_, 8, v___x_4241_);
lean_ctor_set(v___x_4244_, 9, v___x_4242_);
lean_ctor_set(v___x_4244_, 10, v___x_4242_);
lean_ctor_set(v___x_4244_, 11, v___x_4242_);
return v___x_4244_;
}
}
static lean_object* _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__6(void){
_start:
{
lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; 
v___x_4247_ = ((lean_object*)(l_Lean_Meta_Closure_mkValueTypeClosure___closed__5));
v___x_4248_ = lean_unsigned_to_nat(2u);
v___x_4249_ = lean_unsigned_to_nat(424u);
v___x_4250_ = ((lean_object*)(l_Lean_Meta_Closure_mkValueTypeClosure___closed__4));
v___x_4251_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__2));
v___x_4252_ = l_mkPanicMessageWithDecl(v___x_4251_, v___x_4250_, v___x_4249_, v___x_4248_, v___x_4247_);
return v___x_4252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosure(lean_object* v_type_4253_, lean_object* v_value_4254_, uint8_t v_zetaDelta_4255_, lean_object* v_a_4256_, lean_object* v_a_4257_, lean_object* v_a_4258_, lean_object* v_a_4259_){
_start:
{
lean_object* v_lctx_4261_; lean_object* v_decls_4262_; uint8_t v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; 
v_lctx_4261_ = lean_ctor_get(v_a_4256_, 2);
v_decls_4262_ = lean_ctor_get(v_lctx_4261_, 1);
v___x_4263_ = l_Lean_PersistentArray_anyM___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__0(v_decls_4262_);
v___x_4264_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_4264_, 0, v_zetaDelta_4255_);
lean_ctor_set_uint8(v___x_4264_, 1, v___x_4263_);
v___x_4265_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__3, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__3_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__3);
v___x_4266_ = lean_st_mk_ref(v___x_4265_);
v___x_4267_ = l_Lean_Meta_Closure_mkValueTypeClosureAux(v_type_4253_, v_value_4254_, v___x_4264_, v___x_4266_, v_a_4256_, v_a_4257_, v_a_4258_, v_a_4259_);
lean_dec_ref_known(v___x_4264_, 0);
if (lean_ptr_tag(v___x_4267_) == 0)
{
lean_object* v_a_4268_; lean_object* v___x_4269_; lean_object* v_fst_4270_; lean_object* v_snd_4271_; lean_object* v_levelParams_4272_; lean_object* v_levelArgs_4273_; lean_object* v_newLocalDecls_4274_; lean_object* v_newLocalDeclsForMVars_4275_; lean_object* v_newLetDecls_4276_; lean_object* v_exprMVarArgs_4277_; lean_object* v_exprFVarArgs_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; 
v_a_4268_ = lean_ctor_get(v___x_4267_, 0);
lean_inc(v_a_4268_);
lean_dec_ref_known(v___x_4267_, 1);
v___x_4269_ = lean_st_ref_get(v___x_4266_);
lean_dec(v___x_4266_);
v_fst_4270_ = lean_ctor_get(v_a_4268_, 0);
lean_inc(v_fst_4270_);
v_snd_4271_ = lean_ctor_get(v_a_4268_, 1);
lean_inc(v_snd_4271_);
lean_dec(v_a_4268_);
v_levelParams_4272_ = lean_ctor_get(v___x_4269_, 2);
lean_inc_ref(v_levelParams_4272_);
v_levelArgs_4273_ = lean_ctor_get(v___x_4269_, 4);
lean_inc_ref(v_levelArgs_4273_);
v_newLocalDecls_4274_ = lean_ctor_get(v___x_4269_, 5);
lean_inc_ref(v_newLocalDecls_4274_);
v_newLocalDeclsForMVars_4275_ = lean_ctor_get(v___x_4269_, 6);
lean_inc_ref(v_newLocalDeclsForMVars_4275_);
v_newLetDecls_4276_ = lean_ctor_get(v___x_4269_, 7);
lean_inc_ref(v_newLetDecls_4276_);
v_exprMVarArgs_4277_ = lean_ctor_get(v___x_4269_, 9);
lean_inc_ref(v_exprMVarArgs_4277_);
v_exprFVarArgs_4278_ = lean_ctor_get(v___x_4269_, 10);
lean_inc_ref(v_exprFVarArgs_4278_);
lean_dec(v___x_4269_);
v___x_4279_ = l_Array_reverse___redArg(v_newLocalDecls_4274_);
v___x_4280_ = l_Array_reverse___redArg(v_exprFVarArgs_4278_);
v___x_4281_ = l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls(v___x_4279_, v___x_4280_, v_newLocalDeclsForMVars_4275_, v_exprMVarArgs_4277_, v_a_4258_, v_a_4259_);
lean_dec_ref(v_newLocalDeclsForMVars_4275_);
if (lean_ptr_tag(v___x_4281_) == 0)
{
lean_object* v_a_4282_; lean_object* v___x_4284_; uint8_t v_isShared_4285_; uint8_t v_isSharedCheck_4300_; 
v_a_4282_ = lean_ctor_get(v___x_4281_, 0);
v_isSharedCheck_4300_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4300_ == 0)
{
v___x_4284_ = v___x_4281_;
v_isShared_4285_ = v_isSharedCheck_4300_;
goto v_resetjp_4283_;
}
else
{
lean_inc(v_a_4282_);
lean_dec(v___x_4281_);
v___x_4284_ = lean_box(0);
v_isShared_4285_ = v_isSharedCheck_4300_;
goto v_resetjp_4283_;
}
v_resetjp_4283_:
{
lean_object* v_fst_4286_; lean_object* v_snd_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; uint8_t v___x_4293_; 
v_fst_4286_ = lean_ctor_get(v_a_4282_, 0);
lean_inc_n(v_fst_4286_, 2);
v_snd_4287_ = lean_ctor_get(v_a_4282_, 1);
lean_inc(v_snd_4287_);
lean_dec(v_a_4282_);
v___x_4288_ = l_Array_reverse___redArg(v_newLetDecls_4276_);
lean_inc_ref(v___x_4288_);
v___x_4289_ = l_Lean_Meta_Closure_mkForall(v___x_4288_, v_fst_4270_);
lean_dec(v_fst_4270_);
v___x_4290_ = l_Lean_Meta_Closure_mkForall(v_fst_4286_, v___x_4289_);
lean_dec_ref(v___x_4289_);
v___x_4291_ = l_Lean_Meta_Closure_mkLambda(v___x_4288_, v_snd_4271_);
lean_dec(v_snd_4271_);
v___x_4292_ = l_Lean_Meta_Closure_mkLambda(v_fst_4286_, v___x_4291_);
lean_dec_ref(v___x_4291_);
v___x_4293_ = l_Lean_Expr_hasFVar(v___x_4292_);
if (v___x_4293_ == 0)
{
lean_object* v___x_4294_; lean_object* v___x_4296_; 
v___x_4294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4294_, 0, v_levelParams_4272_);
lean_ctor_set(v___x_4294_, 1, v___x_4290_);
lean_ctor_set(v___x_4294_, 2, v___x_4292_);
lean_ctor_set(v___x_4294_, 3, v_levelArgs_4273_);
lean_ctor_set(v___x_4294_, 4, v_snd_4287_);
if (v_isShared_4285_ == 0)
{
lean_ctor_set(v___x_4284_, 0, v___x_4294_);
v___x_4296_ = v___x_4284_;
goto v_reusejp_4295_;
}
else
{
lean_object* v_reuseFailAlloc_4297_; 
v_reuseFailAlloc_4297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4297_, 0, v___x_4294_);
v___x_4296_ = v_reuseFailAlloc_4297_;
goto v_reusejp_4295_;
}
v_reusejp_4295_:
{
return v___x_4296_;
}
}
else
{
lean_object* v___x_4298_; lean_object* v___x_4299_; 
lean_dec_ref(v___x_4292_);
lean_dec_ref(v___x_4290_);
lean_dec(v_snd_4287_);
lean_del_object(v___x_4284_);
lean_dec_ref(v_levelArgs_4273_);
lean_dec_ref(v_levelParams_4272_);
v___x_4298_ = lean_obj_once(&l_Lean_Meta_Closure_mkValueTypeClosure___closed__6, &l_Lean_Meta_Closure_mkValueTypeClosure___closed__6_once, _init_l_Lean_Meta_Closure_mkValueTypeClosure___closed__6);
v___x_4299_ = l_panic___at___00Lean_Meta_Closure_mkValueTypeClosure_spec__1(v___x_4298_, v_a_4256_, v_a_4257_, v_a_4258_, v_a_4259_);
return v___x_4299_;
}
}
}
else
{
lean_object* v_a_4301_; lean_object* v___x_4303_; uint8_t v_isShared_4304_; uint8_t v_isSharedCheck_4308_; 
lean_dec_ref(v_newLetDecls_4276_);
lean_dec_ref(v_levelArgs_4273_);
lean_dec_ref(v_levelParams_4272_);
lean_dec(v_snd_4271_);
lean_dec(v_fst_4270_);
v_a_4301_ = lean_ctor_get(v___x_4281_, 0);
v_isSharedCheck_4308_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4308_ == 0)
{
v___x_4303_ = v___x_4281_;
v_isShared_4304_ = v_isSharedCheck_4308_;
goto v_resetjp_4302_;
}
else
{
lean_inc(v_a_4301_);
lean_dec(v___x_4281_);
v___x_4303_ = lean_box(0);
v_isShared_4304_ = v_isSharedCheck_4308_;
goto v_resetjp_4302_;
}
v_resetjp_4302_:
{
lean_object* v___x_4306_; 
if (v_isShared_4304_ == 0)
{
v___x_4306_ = v___x_4303_;
goto v_reusejp_4305_;
}
else
{
lean_object* v_reuseFailAlloc_4307_; 
v_reuseFailAlloc_4307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4307_, 0, v_a_4301_);
v___x_4306_ = v_reuseFailAlloc_4307_;
goto v_reusejp_4305_;
}
v_reusejp_4305_:
{
return v___x_4306_;
}
}
}
}
else
{
lean_object* v_a_4309_; lean_object* v___x_4311_; uint8_t v_isShared_4312_; uint8_t v_isSharedCheck_4316_; 
lean_dec(v___x_4266_);
v_a_4309_ = lean_ctor_get(v___x_4267_, 0);
v_isSharedCheck_4316_ = !lean_is_exclusive(v___x_4267_);
if (v_isSharedCheck_4316_ == 0)
{
v___x_4311_ = v___x_4267_;
v_isShared_4312_ = v_isSharedCheck_4316_;
goto v_resetjp_4310_;
}
else
{
lean_inc(v_a_4309_);
lean_dec(v___x_4267_);
v___x_4311_ = lean_box(0);
v_isShared_4312_ = v_isSharedCheck_4316_;
goto v_resetjp_4310_;
}
v_resetjp_4310_:
{
lean_object* v___x_4314_; 
if (v_isShared_4312_ == 0)
{
v___x_4314_ = v___x_4311_;
goto v_reusejp_4313_;
}
else
{
lean_object* v_reuseFailAlloc_4315_; 
v_reuseFailAlloc_4315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4315_, 0, v_a_4309_);
v___x_4314_ = v_reuseFailAlloc_4315_;
goto v_reusejp_4313_;
}
v_reusejp_4313_:
{
return v___x_4314_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Closure_mkValueTypeClosure___boxed(lean_object* v_type_4317_, lean_object* v_value_4318_, lean_object* v_zetaDelta_4319_, lean_object* v_a_4320_, lean_object* v_a_4321_, lean_object* v_a_4322_, lean_object* v_a_4323_, lean_object* v_a_4324_){
_start:
{
uint8_t v_zetaDelta_boxed_4325_; lean_object* v_res_4326_; 
v_zetaDelta_boxed_4325_ = lean_unbox(v_zetaDelta_4319_);
v_res_4326_ = l_Lean_Meta_Closure_mkValueTypeClosure(v_type_4317_, v_value_4318_, v_zetaDelta_boxed_4325_, v_a_4320_, v_a_4321_, v_a_4322_, v_a_4323_);
lean_dec(v_a_4323_);
lean_dec_ref(v_a_4322_);
lean_dec(v_a_4321_);
lean_dec_ref(v_a_4320_);
return v_res_4326_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(lean_object* v_name_4327_, lean_object* v_levelParams_4328_, lean_object* v_type_4329_, lean_object* v_value_4330_, lean_object* v_hints_4331_, lean_object* v___y_4332_){
_start:
{
lean_object* v___x_4334_; uint8_t v___y_4336_; lean_object* v_env_4344_; uint8_t v___x_4345_; 
v___x_4334_ = lean_st_ref_get(v___y_4332_);
v_env_4344_ = lean_ctor_get(v___x_4334_, 0);
lean_inc_ref_n(v_env_4344_, 2);
lean_dec(v___x_4334_);
v___x_4345_ = l_Lean_Environment_hasUnsafe(v_env_4344_, v_type_4329_);
if (v___x_4345_ == 0)
{
uint8_t v___x_4346_; 
v___x_4346_ = l_Lean_Environment_hasUnsafe(v_env_4344_, v_value_4330_);
if (v___x_4346_ == 0)
{
uint8_t v___x_4347_; 
v___x_4347_ = 1;
v___y_4336_ = v___x_4347_;
goto v___jp_4335_;
}
else
{
goto v___jp_4342_;
}
}
else
{
lean_dec_ref(v_env_4344_);
goto v___jp_4342_;
}
v___jp_4335_:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; 
lean_inc(v_name_4327_);
v___x_4337_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4337_, 0, v_name_4327_);
lean_ctor_set(v___x_4337_, 1, v_levelParams_4328_);
lean_ctor_set(v___x_4337_, 2, v_type_4329_);
v___x_4338_ = lean_box(0);
v___x_4339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4339_, 0, v_name_4327_);
lean_ctor_set(v___x_4339_, 1, v___x_4338_);
v___x_4340_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_4340_, 0, v___x_4337_);
lean_ctor_set(v___x_4340_, 1, v_value_4330_);
lean_ctor_set(v___x_4340_, 2, v_hints_4331_);
lean_ctor_set(v___x_4340_, 3, v___x_4339_);
lean_ctor_set_uint8(v___x_4340_, sizeof(void*)*4, v___y_4336_);
v___x_4341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4341_, 0, v___x_4340_);
return v___x_4341_;
}
v___jp_4342_:
{
uint8_t v___x_4343_; 
v___x_4343_ = 0;
v___y_4336_ = v___x_4343_;
goto v___jp_4335_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg___boxed(lean_object* v_name_4348_, lean_object* v_levelParams_4349_, lean_object* v_type_4350_, lean_object* v_value_4351_, lean_object* v_hints_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_){
_start:
{
lean_object* v_res_4355_; 
v_res_4355_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(v_name_4348_, v_levelParams_4349_, v_type_4350_, v_value_4351_, v_hints_4352_, v___y_4353_);
lean_dec(v___y_4353_);
return v_res_4355_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0(lean_object* v_name_4356_, lean_object* v_levelParams_4357_, lean_object* v_type_4358_, lean_object* v_value_4359_, lean_object* v_hints_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_){
_start:
{
lean_object* v___x_4366_; 
v___x_4366_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(v_name_4356_, v_levelParams_4357_, v_type_4358_, v_value_4359_, v_hints_4360_, v___y_4364_);
return v___x_4366_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___boxed(lean_object* v_name_4367_, lean_object* v_levelParams_4368_, lean_object* v_type_4369_, lean_object* v_value_4370_, lean_object* v_hints_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_){
_start:
{
lean_object* v_res_4377_; 
v_res_4377_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0(v_name_4367_, v_levelParams_4368_, v_type_4369_, v_value_4370_, v_hints_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_);
lean_dec(v___y_4375_);
lean_dec_ref(v___y_4374_);
lean_dec(v___y_4373_);
lean_dec_ref(v___y_4372_);
return v_res_4377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinition(lean_object* v_name_4378_, lean_object* v_type_4379_, lean_object* v_value_4380_, uint8_t v_zetaDelta_4381_, uint8_t v_compile_4382_, uint8_t v_logCompileErrors_4383_, lean_object* v_a_4384_, lean_object* v_a_4385_, lean_object* v_a_4386_, lean_object* v_a_4387_){
_start:
{
lean_object* v___x_4389_; 
v___x_4389_ = l_Lean_Meta_Closure_mkValueTypeClosure(v_type_4379_, v_value_4380_, v_zetaDelta_4381_, v_a_4384_, v_a_4385_, v_a_4386_, v_a_4387_);
if (lean_ptr_tag(v___x_4389_) == 0)
{
lean_object* v_a_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4441_; 
v_a_4390_ = lean_ctor_get(v___x_4389_, 0);
v_isSharedCheck_4441_ = !lean_is_exclusive(v___x_4389_);
if (v_isSharedCheck_4441_ == 0)
{
v___x_4392_ = v___x_4389_;
v_isShared_4393_ = v_isSharedCheck_4441_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_a_4390_);
lean_dec(v___x_4389_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4441_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v___x_4403_; lean_object* v_env_4404_; lean_object* v_levelParams_4405_; lean_object* v_type_4406_; lean_object* v_value_4407_; uint32_t v___x_4408_; uint32_t v___x_4409_; uint32_t v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v_a_4414_; lean_object* v___x_4416_; uint8_t v_isShared_4417_; uint8_t v_isSharedCheck_4440_; 
v___x_4403_ = lean_st_ref_get(v_a_4387_);
v_env_4404_ = lean_ctor_get(v___x_4403_, 0);
lean_inc_ref(v_env_4404_);
lean_dec(v___x_4403_);
v_levelParams_4405_ = lean_ctor_get(v_a_4390_, 0);
v_type_4406_ = lean_ctor_get(v_a_4390_, 1);
v_value_4407_ = lean_ctor_get(v_a_4390_, 2);
lean_inc_ref_n(v_value_4407_, 2);
v___x_4408_ = l_Lean_getMaxHeight(v_env_4404_, v_value_4407_);
v___x_4409_ = 1;
v___x_4410_ = lean_uint32_add(v___x_4408_, v___x_4409_);
v___x_4411_ = lean_alloc_ctor(2, 0, 4);
lean_ctor_set_uint32(v___x_4411_, 0, v___x_4410_);
lean_inc_ref(v_levelParams_4405_);
v___x_4412_ = lean_array_to_list(v_levelParams_4405_);
lean_inc_ref(v_type_4406_);
lean_inc(v_name_4378_);
v___x_4413_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_Meta_mkAuxDefinition_spec__0___redArg(v_name_4378_, v___x_4412_, v_type_4406_, v_value_4407_, v___x_4411_, v_a_4387_);
v_a_4414_ = lean_ctor_get(v___x_4413_, 0);
v_isSharedCheck_4440_ = !lean_is_exclusive(v___x_4413_);
if (v_isSharedCheck_4440_ == 0)
{
v___x_4416_ = v___x_4413_;
v_isShared_4417_ = v_isSharedCheck_4440_;
goto v_resetjp_4415_;
}
else
{
lean_inc(v_a_4414_);
lean_dec(v___x_4413_);
v___x_4416_ = lean_box(0);
v_isShared_4417_ = v_isSharedCheck_4440_;
goto v_resetjp_4415_;
}
v___jp_4394_:
{
lean_object* v_levelArgs_4395_; lean_object* v_exprArgs_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4401_; 
v_levelArgs_4395_ = lean_ctor_get(v_a_4390_, 3);
lean_inc_ref(v_levelArgs_4395_);
v_exprArgs_4396_ = lean_ctor_get(v_a_4390_, 4);
lean_inc_ref(v_exprArgs_4396_);
lean_dec(v_a_4390_);
v___x_4397_ = lean_array_to_list(v_levelArgs_4395_);
v___x_4398_ = l_Lean_mkConst(v_name_4378_, v___x_4397_);
v___x_4399_ = l_Lean_mkAppN(v___x_4398_, v_exprArgs_4396_);
lean_dec_ref(v_exprArgs_4396_);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 0, v___x_4399_);
v___x_4401_ = v___x_4392_;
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
v_resetjp_4415_:
{
lean_object* v___x_4419_; 
if (v_isShared_4417_ == 0)
{
lean_ctor_set_tag(v___x_4416_, 1);
v___x_4419_ = v___x_4416_;
goto v_reusejp_4418_;
}
else
{
lean_object* v_reuseFailAlloc_4439_; 
v_reuseFailAlloc_4439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4439_, 0, v_a_4414_);
v___x_4419_ = v_reuseFailAlloc_4439_;
goto v_reusejp_4418_;
}
v_reusejp_4418_:
{
uint8_t v___x_4420_; lean_object* v___x_4421_; 
v___x_4420_ = 0;
lean_inc_ref(v___x_4419_);
v___x_4421_ = l_Lean_addDecl(v___x_4419_, v___x_4420_, v_a_4386_, v_a_4387_);
if (lean_ptr_tag(v___x_4421_) == 0)
{
lean_dec_ref_known(v___x_4421_, 1);
if (v_compile_4382_ == 0)
{
lean_dec_ref(v___x_4419_);
goto v___jp_4394_;
}
else
{
lean_object* v___x_4422_; 
v___x_4422_ = l_Lean_compileDecl(v___x_4419_, v_logCompileErrors_4383_, v_a_4386_, v_a_4387_);
if (lean_ptr_tag(v___x_4422_) == 0)
{
lean_dec_ref_known(v___x_4422_, 1);
goto v___jp_4394_;
}
else
{
lean_object* v_a_4423_; lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4430_; 
lean_del_object(v___x_4392_);
lean_dec(v_a_4390_);
lean_dec(v_name_4378_);
v_a_4423_ = lean_ctor_get(v___x_4422_, 0);
v_isSharedCheck_4430_ = !lean_is_exclusive(v___x_4422_);
if (v_isSharedCheck_4430_ == 0)
{
v___x_4425_ = v___x_4422_;
v_isShared_4426_ = v_isSharedCheck_4430_;
goto v_resetjp_4424_;
}
else
{
lean_inc(v_a_4423_);
lean_dec(v___x_4422_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4430_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4428_; 
if (v_isShared_4426_ == 0)
{
v___x_4428_ = v___x_4425_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v_a_4423_);
v___x_4428_ = v_reuseFailAlloc_4429_;
goto v_reusejp_4427_;
}
v_reusejp_4427_:
{
return v___x_4428_;
}
}
}
}
}
else
{
lean_object* v_a_4431_; lean_object* v___x_4433_; uint8_t v_isShared_4434_; uint8_t v_isSharedCheck_4438_; 
lean_dec_ref(v___x_4419_);
lean_del_object(v___x_4392_);
lean_dec(v_a_4390_);
lean_dec(v_name_4378_);
v_a_4431_ = lean_ctor_get(v___x_4421_, 0);
v_isSharedCheck_4438_ = !lean_is_exclusive(v___x_4421_);
if (v_isSharedCheck_4438_ == 0)
{
v___x_4433_ = v___x_4421_;
v_isShared_4434_ = v_isSharedCheck_4438_;
goto v_resetjp_4432_;
}
else
{
lean_inc(v_a_4431_);
lean_dec(v___x_4421_);
v___x_4433_ = lean_box(0);
v_isShared_4434_ = v_isSharedCheck_4438_;
goto v_resetjp_4432_;
}
v_resetjp_4432_:
{
lean_object* v___x_4436_; 
if (v_isShared_4434_ == 0)
{
v___x_4436_ = v___x_4433_;
goto v_reusejp_4435_;
}
else
{
lean_object* v_reuseFailAlloc_4437_; 
v_reuseFailAlloc_4437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4437_, 0, v_a_4431_);
v___x_4436_ = v_reuseFailAlloc_4437_;
goto v_reusejp_4435_;
}
v_reusejp_4435_:
{
return v___x_4436_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4442_; lean_object* v___x_4444_; uint8_t v_isShared_4445_; uint8_t v_isSharedCheck_4449_; 
lean_dec(v_name_4378_);
v_a_4442_ = lean_ctor_get(v___x_4389_, 0);
v_isSharedCheck_4449_ = !lean_is_exclusive(v___x_4389_);
if (v_isSharedCheck_4449_ == 0)
{
v___x_4444_ = v___x_4389_;
v_isShared_4445_ = v_isSharedCheck_4449_;
goto v_resetjp_4443_;
}
else
{
lean_inc(v_a_4442_);
lean_dec(v___x_4389_);
v___x_4444_ = lean_box(0);
v_isShared_4445_ = v_isSharedCheck_4449_;
goto v_resetjp_4443_;
}
v_resetjp_4443_:
{
lean_object* v___x_4447_; 
if (v_isShared_4445_ == 0)
{
v___x_4447_ = v___x_4444_;
goto v_reusejp_4446_;
}
else
{
lean_object* v_reuseFailAlloc_4448_; 
v_reuseFailAlloc_4448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4448_, 0, v_a_4442_);
v___x_4447_ = v_reuseFailAlloc_4448_;
goto v_reusejp_4446_;
}
v_reusejp_4446_:
{
return v___x_4447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinition___boxed(lean_object* v_name_4450_, lean_object* v_type_4451_, lean_object* v_value_4452_, lean_object* v_zetaDelta_4453_, lean_object* v_compile_4454_, lean_object* v_logCompileErrors_4455_, lean_object* v_a_4456_, lean_object* v_a_4457_, lean_object* v_a_4458_, lean_object* v_a_4459_, lean_object* v_a_4460_){
_start:
{
uint8_t v_zetaDelta_boxed_4461_; uint8_t v_compile_boxed_4462_; uint8_t v_logCompileErrors_boxed_4463_; lean_object* v_res_4464_; 
v_zetaDelta_boxed_4461_ = lean_unbox(v_zetaDelta_4453_);
v_compile_boxed_4462_ = lean_unbox(v_compile_4454_);
v_logCompileErrors_boxed_4463_ = lean_unbox(v_logCompileErrors_4455_);
v_res_4464_ = l_Lean_Meta_mkAuxDefinition(v_name_4450_, v_type_4451_, v_value_4452_, v_zetaDelta_boxed_4461_, v_compile_boxed_4462_, v_logCompileErrors_boxed_4463_, v_a_4456_, v_a_4457_, v_a_4458_, v_a_4459_);
lean_dec(v_a_4459_);
lean_dec_ref(v_a_4458_);
lean_dec(v_a_4457_);
lean_dec_ref(v_a_4456_);
return v_res_4464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinitionFor(lean_object* v_name_4465_, lean_object* v_value_4466_, uint8_t v_zetaDelta_4467_, uint8_t v_compile_4468_, uint8_t v_logCompileErrors_4469_, lean_object* v_a_4470_, lean_object* v_a_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_){
_start:
{
lean_object* v___x_4475_; 
lean_inc_ref(v_value_4466_);
v___x_4475_ = lean_infer_type(v_value_4466_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
if (lean_ptr_tag(v___x_4475_) == 0)
{
lean_object* v_a_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; 
v_a_4476_ = lean_ctor_get(v___x_4475_, 0);
lean_inc(v_a_4476_);
lean_dec_ref_known(v___x_4475_, 1);
v___x_4477_ = l_Lean_Expr_headBeta(v_a_4476_);
lean_dec(v_a_4476_);
v___x_4478_ = l_Lean_Meta_mkAuxDefinition(v_name_4465_, v___x_4477_, v_value_4466_, v_zetaDelta_4467_, v_compile_4468_, v_logCompileErrors_4469_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
return v___x_4478_;
}
else
{
lean_dec_ref(v_value_4466_);
lean_dec(v_name_4465_);
return v___x_4475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxDefinitionFor___boxed(lean_object* v_name_4479_, lean_object* v_value_4480_, lean_object* v_zetaDelta_4481_, lean_object* v_compile_4482_, lean_object* v_logCompileErrors_4483_, lean_object* v_a_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_){
_start:
{
uint8_t v_zetaDelta_boxed_4489_; uint8_t v_compile_boxed_4490_; uint8_t v_logCompileErrors_boxed_4491_; lean_object* v_res_4492_; 
v_zetaDelta_boxed_4489_ = lean_unbox(v_zetaDelta_4481_);
v_compile_boxed_4490_ = lean_unbox(v_compile_4482_);
v_logCompileErrors_boxed_4491_ = lean_unbox(v_logCompileErrors_4483_);
v_res_4492_ = l_Lean_Meta_mkAuxDefinitionFor(v_name_4479_, v_value_4480_, v_zetaDelta_boxed_4489_, v_compile_boxed_4490_, v_logCompileErrors_boxed_4491_, v_a_4484_, v_a_4485_, v_a_4486_, v_a_4487_);
lean_dec(v_a_4487_);
lean_dec_ref(v_a_4486_);
lean_dec(v_a_4485_);
lean_dec_ref(v_a_4484_);
return v_res_4492_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4493_; lean_object* v___x_4494_; lean_object* v___x_4495_; 
v___x_4493_ = lean_unsigned_to_nat(32u);
v___x_4494_ = lean_mk_empty_array_with_capacity(v___x_4493_);
v___x_4495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4495_, 0, v___x_4494_);
return v___x_4495_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_4496_; lean_object* v___x_4497_; lean_object* v___x_4498_; lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; 
v___x_4496_ = ((size_t)5ULL);
v___x_4497_ = lean_unsigned_to_nat(0u);
v___x_4498_ = lean_unsigned_to_nat(32u);
v___x_4499_ = lean_mk_empty_array_with_capacity(v___x_4498_);
v___x_4500_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__0);
v___x_4501_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4501_, 0, v___x_4500_);
lean_ctor_set(v___x_4501_, 1, v___x_4499_);
lean_ctor_set(v___x_4501_, 2, v___x_4497_);
lean_ctor_set(v___x_4501_, 3, v___x_4497_);
lean_ctor_set_usize(v___x_4501_, 4, v___x_4496_);
return v___x_4501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(lean_object* v___y_4502_){
_start:
{
lean_object* v___x_4504_; lean_object* v_traceState_4505_; lean_object* v_traces_4506_; lean_object* v___x_4507_; lean_object* v_traceState_4508_; lean_object* v_env_4509_; lean_object* v_nextMacroScope_4510_; lean_object* v_ngen_4511_; lean_object* v_auxDeclNGen_4512_; lean_object* v_cache_4513_; lean_object* v_recordedDeps_4514_; lean_object* v_messages_4515_; lean_object* v_infoState_4516_; lean_object* v_snapshotTasks_4517_; lean_object* v___x_4519_; uint8_t v_isShared_4520_; uint8_t v_isSharedCheck_4536_; 
v___x_4504_ = lean_st_ref_get(v___y_4502_);
v_traceState_4505_ = lean_ctor_get(v___x_4504_, 4);
lean_inc_ref(v_traceState_4505_);
lean_dec(v___x_4504_);
v_traces_4506_ = lean_ctor_get(v_traceState_4505_, 0);
lean_inc_ref(v_traces_4506_);
lean_dec_ref(v_traceState_4505_);
v___x_4507_ = lean_st_ref_take(v___y_4502_);
v_traceState_4508_ = lean_ctor_get(v___x_4507_, 4);
v_env_4509_ = lean_ctor_get(v___x_4507_, 0);
v_nextMacroScope_4510_ = lean_ctor_get(v___x_4507_, 1);
v_ngen_4511_ = lean_ctor_get(v___x_4507_, 2);
v_auxDeclNGen_4512_ = lean_ctor_get(v___x_4507_, 3);
v_cache_4513_ = lean_ctor_get(v___x_4507_, 5);
v_recordedDeps_4514_ = lean_ctor_get(v___x_4507_, 6);
v_messages_4515_ = lean_ctor_get(v___x_4507_, 7);
v_infoState_4516_ = lean_ctor_get(v___x_4507_, 8);
v_snapshotTasks_4517_ = lean_ctor_get(v___x_4507_, 9);
v_isSharedCheck_4536_ = !lean_is_exclusive(v___x_4507_);
if (v_isSharedCheck_4536_ == 0)
{
v___x_4519_ = v___x_4507_;
v_isShared_4520_ = v_isSharedCheck_4536_;
goto v_resetjp_4518_;
}
else
{
lean_inc(v_snapshotTasks_4517_);
lean_inc(v_infoState_4516_);
lean_inc(v_messages_4515_);
lean_inc(v_recordedDeps_4514_);
lean_inc(v_cache_4513_);
lean_inc(v_traceState_4508_);
lean_inc(v_auxDeclNGen_4512_);
lean_inc(v_ngen_4511_);
lean_inc(v_nextMacroScope_4510_);
lean_inc(v_env_4509_);
lean_dec(v___x_4507_);
v___x_4519_ = lean_box(0);
v_isShared_4520_ = v_isSharedCheck_4536_;
goto v_resetjp_4518_;
}
v_resetjp_4518_:
{
uint64_t v_tid_4521_; lean_object* v___x_4523_; uint8_t v_isShared_4524_; uint8_t v_isSharedCheck_4534_; 
v_tid_4521_ = lean_ctor_get_uint64(v_traceState_4508_, sizeof(void*)*1);
v_isSharedCheck_4534_ = !lean_is_exclusive(v_traceState_4508_);
if (v_isSharedCheck_4534_ == 0)
{
lean_object* v_unused_4535_; 
v_unused_4535_ = lean_ctor_get(v_traceState_4508_, 0);
lean_dec(v_unused_4535_);
v___x_4523_ = v_traceState_4508_;
v_isShared_4524_ = v_isSharedCheck_4534_;
goto v_resetjp_4522_;
}
else
{
lean_dec(v_traceState_4508_);
v___x_4523_ = lean_box(0);
v_isShared_4524_ = v_isSharedCheck_4534_;
goto v_resetjp_4522_;
}
v_resetjp_4522_:
{
lean_object* v___x_4525_; lean_object* v___x_4527_; 
v___x_4525_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___closed__1);
if (v_isShared_4524_ == 0)
{
lean_ctor_set(v___x_4523_, 0, v___x_4525_);
v___x_4527_ = v___x_4523_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v___x_4525_);
lean_ctor_set_uint64(v_reuseFailAlloc_4533_, sizeof(void*)*1, v_tid_4521_);
v___x_4527_ = v_reuseFailAlloc_4533_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
lean_object* v___x_4529_; 
if (v_isShared_4520_ == 0)
{
lean_ctor_set(v___x_4519_, 4, v___x_4527_);
v___x_4529_ = v___x_4519_;
goto v_reusejp_4528_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v_env_4509_);
lean_ctor_set(v_reuseFailAlloc_4532_, 1, v_nextMacroScope_4510_);
lean_ctor_set(v_reuseFailAlloc_4532_, 2, v_ngen_4511_);
lean_ctor_set(v_reuseFailAlloc_4532_, 3, v_auxDeclNGen_4512_);
lean_ctor_set(v_reuseFailAlloc_4532_, 4, v___x_4527_);
lean_ctor_set(v_reuseFailAlloc_4532_, 5, v_cache_4513_);
lean_ctor_set(v_reuseFailAlloc_4532_, 6, v_recordedDeps_4514_);
lean_ctor_set(v_reuseFailAlloc_4532_, 7, v_messages_4515_);
lean_ctor_set(v_reuseFailAlloc_4532_, 8, v_infoState_4516_);
lean_ctor_set(v_reuseFailAlloc_4532_, 9, v_snapshotTasks_4517_);
v___x_4529_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4528_;
}
v_reusejp_4528_:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4530_ = lean_st_ref_put(v___y_4502_, v___x_4529_);
v___x_4531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4531_, 0, v_traces_4506_);
return v___x_4531_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg___boxed(lean_object* v___y_4537_, lean_object* v___y_4538_){
_start:
{
lean_object* v_res_4539_; 
v_res_4539_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(v___y_4537_);
lean_dec(v___y_4537_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0(lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_){
_start:
{
lean_object* v___x_4545_; 
v___x_4545_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(v___y_4543_);
return v___x_4545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___boxed(lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_){
_start:
{
lean_object* v_res_4551_; 
v_res_4551_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0(v___y_4546_, v___y_4547_, v___y_4548_, v___y_4549_);
lean_dec(v___y_4549_);
lean_dec_ref(v___y_4548_);
lean_dec(v___y_4547_);
lean_dec_ref(v___y_4546_);
return v_res_4551_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(lean_object* v_opts_4552_, lean_object* v_opt_4553_){
_start:
{
lean_object* v_name_4554_; lean_object* v_defValue_4555_; lean_object* v_map_4556_; lean_object* v___x_4557_; 
v_name_4554_ = lean_ctor_get(v_opt_4553_, 0);
v_defValue_4555_ = lean_ctor_get(v_opt_4553_, 1);
v_map_4556_ = lean_ctor_get(v_opts_4552_, 0);
v___x_4557_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4556_, v_name_4554_);
if (!lean_is_scalar(v___x_4557_))
{
lean_object* v_val_4559_; 
v_val_4559_ = lean_ctor_get(v___x_4557_, 0);
lean_inc(v_val_4559_);
lean_dec_ref_known(v___x_4557_, 1);
if (lean_obj_tag(v_val_4559_) == 1)
{
uint8_t v_v_4560_; 
v_v_4560_ = lean_ctor_get_uint8(v_val_4559_, 0);
lean_dec_ref_known(v_val_4559_, 0);
return v_v_4560_;
}
else
{
uint8_t v___x_4561_; 
lean_dec(v_val_4559_);
v___x_4561_ = lean_unbox(v_defValue_4555_);
return v___x_4561_;
}
}
else
{
uint8_t v___x_4558_; 
v___x_4558_ = lean_unbox(v_defValue_4555_);
return v___x_4558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1___boxed(lean_object* v_opts_4562_, lean_object* v_opt_4563_){
_start:
{
uint8_t v_res_4564_; lean_object* v_r_4565_; 
v_res_4564_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_opts_4562_, v_opt_4563_);
lean_dec_ref(v_opt_4563_);
lean_dec_ref(v_opts_4562_);
v_r_4565_ = lean_box(v_res_4564_);
return v_r_4565_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(lean_object* v_category_4566_, lean_object* v_opts_4567_, lean_object* v_act_4568_, lean_object* v_decl_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_){
_start:
{
lean_object* v___x_4575_; lean_object* v___x_4576_; 
lean_inc(v___y_4573_);
lean_inc_ref(v___y_4572_);
lean_inc(v___y_4571_);
lean_inc_ref(v___y_4570_);
v___x_4575_ = lean_apply_4(v_act_4568_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_);
v___x_4576_ = l_Lean_profileitIOUnsafe___redArg(v_category_4566_, v_opts_4567_, v___x_4575_, v_decl_4569_);
return v___x_4576_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg___boxed(lean_object* v_category_4577_, lean_object* v_opts_4578_, lean_object* v_act_4579_, lean_object* v_decl_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_){
_start:
{
lean_object* v_res_4586_; 
v_res_4586_ = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(v_category_4577_, v_opts_4578_, v_act_4579_, v_decl_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
lean_dec(v___y_4582_);
lean_dec_ref(v___y_4581_);
lean_dec_ref(v_opts_4578_);
lean_dec_ref(v_category_4577_);
return v_res_4586_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3(lean_object* v_00_u03b1_4587_, lean_object* v_category_4588_, lean_object* v_opts_4589_, lean_object* v_act_4590_, lean_object* v_decl_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(v_category_4588_, v_opts_4589_, v_act_4590_, v_decl_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_);
return v___x_4597_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___boxed(lean_object* v_00_u03b1_4598_, lean_object* v_category_4599_, lean_object* v_opts_4600_, lean_object* v_act_4601_, lean_object* v_decl_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_){
_start:
{
lean_object* v_res_4608_; 
v_res_4608_ = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3(v_00_u03b1_4598_, v_category_4599_, v_opts_4600_, v_act_4601_, v_decl_4602_, v___y_4603_, v___y_4604_, v___y_4605_, v___y_4606_);
lean_dec(v___y_4606_);
lean_dec_ref(v___y_4605_);
lean_dec(v___y_4604_);
lean_dec_ref(v___y_4603_);
lean_dec_ref(v_opts_4600_);
lean_dec_ref(v_category_4599_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__0(lean_object* v___x_4609_, lean_object* v_x_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_){
_start:
{
lean_object* v___x_4616_; lean_object* v___x_4617_; 
v___x_4616_ = l_Lean_stringToMessageData(v___x_4609_);
v___x_4617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4617_, 0, v___x_4616_);
return v___x_4617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__0___boxed(lean_object* v___x_4618_, lean_object* v_x_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_){
_start:
{
lean_object* v_res_4625_; 
v_res_4625_ = l_Lean_Meta_mkAuxTheorem___lam__0(v___x_4618_, v_x_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_);
lean_dec(v___y_4623_);
lean_dec_ref(v___y_4622_);
lean_dec(v___y_4621_);
lean_dec_ref(v___y_4620_);
lean_dec_ref(v_x_4619_);
return v_res_4625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(lean_object* v_opts_4626_, lean_object* v_opt_4627_){
_start:
{
lean_object* v_name_4628_; lean_object* v_defValue_4629_; lean_object* v_map_4630_; lean_object* v___x_4631_; 
v_name_4628_ = lean_ctor_get(v_opt_4627_, 0);
v_defValue_4629_ = lean_ctor_get(v_opt_4627_, 1);
v_map_4630_ = lean_ctor_get(v_opts_4626_, 0);
v___x_4631_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4630_, v_name_4628_);
if (!lean_is_scalar(v___x_4631_))
{
lean_object* v_val_4632_; 
v_val_4632_ = lean_ctor_get(v___x_4631_, 0);
lean_inc(v_val_4632_);
lean_dec_ref_known(v___x_4631_, 1);
if (lean_obj_tag(v_val_4632_) == 3)
{
lean_object* v_v_4633_; 
v_v_4633_ = lean_ctor_get(v_val_4632_, 0);
lean_inc(v_v_4633_);
lean_dec_ref_known(v_val_4632_, 1);
return v_v_4633_;
}
else
{
lean_dec(v_val_4632_);
lean_inc(v_defValue_4629_);
return v_defValue_4629_;
}
}
else
{
lean_inc(v_defValue_4629_);
return v_defValue_4629_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5___boxed(lean_object* v_opts_4634_, lean_object* v_opt_4635_){
_start:
{
lean_object* v_res_4636_; 
v_res_4636_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(v_opts_4634_, v_opt_4635_);
lean_dec_ref(v_opt_4635_);
lean_dec_ref(v_opts_4634_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(lean_object* v_x_4637_){
_start:
{
if (lean_ptr_tag(v_x_4637_) == 0)
{
lean_object* v_a_4639_; lean_object* v___x_4641_; uint8_t v_isShared_4642_; uint8_t v_isSharedCheck_4646_; 
v_a_4639_ = lean_ctor_get(v_x_4637_, 0);
v_isSharedCheck_4646_ = !lean_is_exclusive(v_x_4637_);
if (v_isSharedCheck_4646_ == 0)
{
v___x_4641_ = v_x_4637_;
v_isShared_4642_ = v_isSharedCheck_4646_;
goto v_resetjp_4640_;
}
else
{
lean_inc(v_a_4639_);
lean_dec(v_x_4637_);
v___x_4641_ = lean_box(0);
v_isShared_4642_ = v_isSharedCheck_4646_;
goto v_resetjp_4640_;
}
v_resetjp_4640_:
{
lean_object* v___x_4644_; 
if (v_isShared_4642_ == 0)
{
lean_ctor_set_tag(v___x_4641_, 1);
v___x_4644_ = v___x_4641_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4645_; 
v_reuseFailAlloc_4645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4645_, 0, v_a_4639_);
v___x_4644_ = v_reuseFailAlloc_4645_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
return v___x_4644_;
}
}
}
else
{
lean_object* v_a_4647_; lean_object* v___x_4649_; uint8_t v_isShared_4650_; uint8_t v_isSharedCheck_4654_; 
v_a_4647_ = lean_ctor_get(v_x_4637_, 0);
v_isSharedCheck_4654_ = !lean_is_exclusive(v_x_4637_);
if (v_isSharedCheck_4654_ == 0)
{
v___x_4649_ = v_x_4637_;
v_isShared_4650_ = v_isSharedCheck_4654_;
goto v_resetjp_4648_;
}
else
{
lean_inc(v_a_4647_);
lean_dec(v_x_4637_);
v___x_4649_ = lean_box(0);
v_isShared_4650_ = v_isSharedCheck_4654_;
goto v_resetjp_4648_;
}
v_resetjp_4648_:
{
lean_object* v___x_4652_; 
if (v_isShared_4650_ == 0)
{
lean_ctor_set_tag(v___x_4649_, 0);
v___x_4652_ = v___x_4649_;
goto v_reusejp_4651_;
}
else
{
lean_object* v_reuseFailAlloc_4653_; 
v_reuseFailAlloc_4653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4653_, 0, v_a_4647_);
v___x_4652_ = v_reuseFailAlloc_4653_;
goto v_reusejp_4651_;
}
v_reusejp_4651_:
{
return v___x_4652_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg___boxed(lean_object* v_x_4655_, lean_object* v___y_4656_){
_start:
{
lean_object* v_res_4657_; 
v_res_4657_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_x_4655_);
return v_res_4657_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(lean_object* v_e_4658_){
_start:
{
if (lean_ptr_tag(v_e_4658_) == 0)
{
uint8_t v___x_4659_; 
v___x_4659_ = 2;
return v___x_4659_;
}
else
{
uint8_t v___x_4660_; 
v___x_4660_ = 0;
return v___x_4660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4___boxed(lean_object* v_e_4661_){
_start:
{
uint8_t v_res_4662_; lean_object* v_r_4663_; 
v_res_4662_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(v_e_4661_);
lean_dec_ref(v_e_4661_);
v_r_4663_ = lean_box(v_res_4662_);
return v_r_4663_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(lean_object* v_msgData_4664_, lean_object* v___y_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_){
_start:
{
lean_object* v___x_4670_; lean_object* v_env_4671_; uint8_t v___x_4672_; lean_object* v_env_4673_; lean_object* v___x_4674_; lean_object* v_toCold_4675_; lean_object* v_mctx_4676_; lean_object* v_lctx_4677_; lean_object* v_options_4678_; lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; 
v___x_4670_ = lean_st_ref_get(v___y_4668_);
v_env_4671_ = lean_ctor_get(v___x_4670_, 0);
lean_inc_ref(v_env_4671_);
lean_dec(v___x_4670_);
v___x_4672_ = 0;
v_env_4673_ = l_Lean_Environment_setRecordingDeps(v_env_4671_, v___x_4672_);
v___x_4674_ = lean_st_ref_get(v___y_4666_);
v_toCold_4675_ = lean_ctor_get(v___y_4667_, 0);
v_mctx_4676_ = lean_ctor_get(v___x_4674_, 0);
lean_inc_ref(v_mctx_4676_);
lean_dec(v___x_4674_);
v_lctx_4677_ = lean_ctor_get(v___y_4665_, 2);
v_options_4678_ = lean_ctor_get(v_toCold_4675_, 2);
lean_inc_ref(v_options_4678_);
lean_inc_ref(v_lctx_4677_);
v___x_4679_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4679_, 0, v_env_4673_);
lean_ctor_set(v___x_4679_, 1, v_mctx_4676_);
lean_ctor_set(v___x_4679_, 2, v_lctx_4677_);
lean_ctor_set(v___x_4679_, 3, v_options_4678_);
v___x_4680_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4680_, 0, v___x_4679_);
lean_ctor_set(v___x_4680_, 1, v_msgData_4664_);
v___x_4681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4681_, 0, v___x_4680_);
return v___x_4681_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_){
_start:
{
lean_object* v_res_4688_; 
v_res_4688_ = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(v_msgData_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_);
lean_dec(v___y_4686_);
lean_dec_ref(v___y_4685_);
lean_dec(v___y_4684_);
lean_dec_ref(v___y_4683_);
return v_res_4688_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(size_t v_sz_4689_, size_t v_i_4690_, lean_object* v_bs_4691_){
_start:
{
uint8_t v___x_4692_; 
v___x_4692_ = lean_usize_dec_lt(v_i_4690_, v_sz_4689_);
if (v___x_4692_ == 0)
{
return v_bs_4691_;
}
else
{
lean_object* v_v_4693_; lean_object* v_msg_4694_; lean_object* v___x_4695_; lean_object* v_bs_x27_4696_; size_t v___x_4697_; size_t v___x_4698_; lean_object* v___x_4699_; 
v_v_4693_ = lean_array_uget_borrowed(v_bs_4691_, v_i_4690_);
v_msg_4694_ = lean_ctor_get(v_v_4693_, 1);
lean_inc_ref(v_msg_4694_);
v___x_4695_ = lean_unsigned_to_nat(0u);
v_bs_x27_4696_ = lean_array_uset(v_bs_4691_, v_i_4690_, v___x_4695_);
v___x_4697_ = ((size_t)1ULL);
v___x_4698_ = lean_usize_add(v_i_4690_, v___x_4697_);
v___x_4699_ = lean_array_uset(v_bs_x27_4696_, v_i_4690_, v_msg_4694_);
v_i_4690_ = v___x_4698_;
v_bs_4691_ = v___x_4699_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_4701_, lean_object* v_i_4702_, lean_object* v_bs_4703_){
_start:
{
size_t v_sz_boxed_4704_; size_t v_i_boxed_4705_; lean_object* v_res_4706_; 
v_sz_boxed_4704_ = lean_unbox_usize(v_sz_4701_);
lean_dec(v_sz_4701_);
v_i_boxed_4705_ = lean_unbox_usize(v_i_4702_);
lean_dec(v_i_4702_);
v_res_4706_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(v_sz_boxed_4704_, v_i_boxed_4705_, v_bs_4703_);
return v_res_4706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(lean_object* v_oldTraces_4707_, lean_object* v_data_4708_, lean_object* v_ref_4709_, lean_object* v_msg_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_){
_start:
{
lean_object* v_toCold_4716_; lean_object* v_currRecDepth_4717_; lean_object* v_ref_4718_; uint16_t v_optionFlags_4719_; uint8_t v_suppressElabErrors_4720_; uint8_t v_checkDeprecated_4721_; uint8_t v_isRecordingDeps_4722_; lean_object* v_ref_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v_traceState_4726_; lean_object* v_traces_4727_; lean_object* v___x_4728_; size_t v_sz_4729_; size_t v___x_4730_; lean_object* v___x_4731_; lean_object* v_msg_4732_; lean_object* v___x_4733_; lean_object* v_a_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4772_; 
v_toCold_4716_ = lean_ctor_get(v___y_4713_, 0);
v_currRecDepth_4717_ = lean_ctor_get(v___y_4713_, 1);
v_ref_4718_ = lean_ctor_get(v___y_4713_, 2);
v_optionFlags_4719_ = lean_ctor_get_uint16(v___y_4713_, sizeof(void*)*3);
v_suppressElabErrors_4720_ = lean_ctor_get_uint8(v___y_4713_, sizeof(void*)*3 + 2);
v_checkDeprecated_4721_ = lean_ctor_get_uint8(v___y_4713_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4722_ = lean_ctor_get_uint8(v___y_4713_, sizeof(void*)*3 + 4);
v_ref_4723_ = l_Lean_replaceRef(v_ref_4709_, v_ref_4718_);
lean_inc(v_currRecDepth_4717_);
lean_inc_ref(v_toCold_4716_);
v___x_4724_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4724_, 0, v_toCold_4716_);
lean_ctor_set(v___x_4724_, 1, v_currRecDepth_4717_);
lean_ctor_set(v___x_4724_, 2, v_ref_4723_);
lean_ctor_set_uint16(v___x_4724_, sizeof(void*)*3, v_optionFlags_4719_);
lean_ctor_set_uint8(v___x_4724_, sizeof(void*)*3 + 2, v_suppressElabErrors_4720_);
lean_ctor_set_uint8(v___x_4724_, sizeof(void*)*3 + 3, v_checkDeprecated_4721_);
lean_ctor_set_uint8(v___x_4724_, sizeof(void*)*3 + 4, v_isRecordingDeps_4722_);
v___x_4725_ = lean_st_ref_get(v___y_4714_);
v_traceState_4726_ = lean_ctor_get(v___x_4725_, 4);
lean_inc_ref(v_traceState_4726_);
lean_dec(v___x_4725_);
v_traces_4727_ = lean_ctor_get(v_traceState_4726_, 0);
lean_inc_ref(v_traces_4727_);
lean_dec_ref(v_traceState_4726_);
v___x_4728_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4727_);
lean_dec_ref(v_traces_4727_);
v_sz_4729_ = lean_array_size(v___x_4728_);
v___x_4730_ = ((size_t)0ULL);
v___x_4731_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__4(v_sz_4729_, v___x_4730_, v___x_4728_);
v_msg_4732_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4732_, 0, v_data_4708_);
lean_ctor_set(v_msg_4732_, 1, v_msg_4710_);
lean_ctor_set(v_msg_4732_, 2, v___x_4731_);
v___x_4733_ = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2_spec__5(v_msg_4732_, v___y_4711_, v___y_4712_, v___x_4724_, v___y_4714_);
lean_dec_ref_known(v___x_4724_, 3);
v_a_4734_ = lean_ctor_get(v___x_4733_, 0);
v_isSharedCheck_4772_ = !lean_is_exclusive(v___x_4733_);
if (v_isSharedCheck_4772_ == 0)
{
v___x_4736_ = v___x_4733_;
v_isShared_4737_ = v_isSharedCheck_4772_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_a_4734_);
lean_dec(v___x_4733_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4772_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___x_4738_; lean_object* v_traceState_4739_; lean_object* v_env_4740_; lean_object* v_nextMacroScope_4741_; lean_object* v_ngen_4742_; lean_object* v_auxDeclNGen_4743_; lean_object* v_cache_4744_; lean_object* v_recordedDeps_4745_; lean_object* v_messages_4746_; lean_object* v_infoState_4747_; lean_object* v_snapshotTasks_4748_; lean_object* v___x_4750_; uint8_t v_isShared_4751_; uint8_t v_isSharedCheck_4771_; 
v___x_4738_ = lean_st_ref_take(v___y_4714_);
v_traceState_4739_ = lean_ctor_get(v___x_4738_, 4);
v_env_4740_ = lean_ctor_get(v___x_4738_, 0);
v_nextMacroScope_4741_ = lean_ctor_get(v___x_4738_, 1);
v_ngen_4742_ = lean_ctor_get(v___x_4738_, 2);
v_auxDeclNGen_4743_ = lean_ctor_get(v___x_4738_, 3);
v_cache_4744_ = lean_ctor_get(v___x_4738_, 5);
v_recordedDeps_4745_ = lean_ctor_get(v___x_4738_, 6);
v_messages_4746_ = lean_ctor_get(v___x_4738_, 7);
v_infoState_4747_ = lean_ctor_get(v___x_4738_, 8);
v_snapshotTasks_4748_ = lean_ctor_get(v___x_4738_, 9);
v_isSharedCheck_4771_ = !lean_is_exclusive(v___x_4738_);
if (v_isSharedCheck_4771_ == 0)
{
v___x_4750_ = v___x_4738_;
v_isShared_4751_ = v_isSharedCheck_4771_;
goto v_resetjp_4749_;
}
else
{
lean_inc(v_snapshotTasks_4748_);
lean_inc(v_infoState_4747_);
lean_inc(v_messages_4746_);
lean_inc(v_recordedDeps_4745_);
lean_inc(v_cache_4744_);
lean_inc(v_traceState_4739_);
lean_inc(v_auxDeclNGen_4743_);
lean_inc(v_ngen_4742_);
lean_inc(v_nextMacroScope_4741_);
lean_inc(v_env_4740_);
lean_dec(v___x_4738_);
v___x_4750_ = lean_box(0);
v_isShared_4751_ = v_isSharedCheck_4771_;
goto v_resetjp_4749_;
}
v_resetjp_4749_:
{
uint64_t v_tid_4752_; lean_object* v___x_4754_; uint8_t v_isShared_4755_; uint8_t v_isSharedCheck_4769_; 
v_tid_4752_ = lean_ctor_get_uint64(v_traceState_4739_, sizeof(void*)*1);
v_isSharedCheck_4769_ = !lean_is_exclusive(v_traceState_4739_);
if (v_isSharedCheck_4769_ == 0)
{
lean_object* v_unused_4770_; 
v_unused_4770_ = lean_ctor_get(v_traceState_4739_, 0);
lean_dec(v_unused_4770_);
v___x_4754_ = v_traceState_4739_;
v_isShared_4755_ = v_isSharedCheck_4769_;
goto v_resetjp_4753_;
}
else
{
lean_dec(v_traceState_4739_);
v___x_4754_ = lean_box(0);
v_isShared_4755_ = v_isSharedCheck_4769_;
goto v_resetjp_4753_;
}
v_resetjp_4753_:
{
lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4760_; 
v___x_4756_ = lean_box(0);
v___x_4757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4757_, 0, v_ref_4709_);
lean_ctor_set(v___x_4757_, 1, v_a_4734_);
v___x_4758_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4707_, v___x_4757_);
if (v_isShared_4755_ == 0)
{
lean_ctor_set(v___x_4754_, 0, v___x_4758_);
v___x_4760_ = v___x_4754_;
goto v_reusejp_4759_;
}
else
{
lean_object* v_reuseFailAlloc_4768_; 
v_reuseFailAlloc_4768_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4768_, 0, v___x_4758_);
lean_ctor_set_uint64(v_reuseFailAlloc_4768_, sizeof(void*)*1, v_tid_4752_);
v___x_4760_ = v_reuseFailAlloc_4768_;
goto v_reusejp_4759_;
}
v_reusejp_4759_:
{
lean_object* v___x_4762_; 
if (v_isShared_4751_ == 0)
{
lean_ctor_set(v___x_4750_, 4, v___x_4760_);
v___x_4762_ = v___x_4750_;
goto v_reusejp_4761_;
}
else
{
lean_object* v_reuseFailAlloc_4767_; 
v_reuseFailAlloc_4767_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4767_, 0, v_env_4740_);
lean_ctor_set(v_reuseFailAlloc_4767_, 1, v_nextMacroScope_4741_);
lean_ctor_set(v_reuseFailAlloc_4767_, 2, v_ngen_4742_);
lean_ctor_set(v_reuseFailAlloc_4767_, 3, v_auxDeclNGen_4743_);
lean_ctor_set(v_reuseFailAlloc_4767_, 4, v___x_4760_);
lean_ctor_set(v_reuseFailAlloc_4767_, 5, v_cache_4744_);
lean_ctor_set(v_reuseFailAlloc_4767_, 6, v_recordedDeps_4745_);
lean_ctor_set(v_reuseFailAlloc_4767_, 7, v_messages_4746_);
lean_ctor_set(v_reuseFailAlloc_4767_, 8, v_infoState_4747_);
lean_ctor_set(v_reuseFailAlloc_4767_, 9, v_snapshotTasks_4748_);
v___x_4762_ = v_reuseFailAlloc_4767_;
goto v_reusejp_4761_;
}
v_reusejp_4761_:
{
lean_object* v___x_4763_; lean_object* v___x_4765_; 
v___x_4763_ = lean_st_ref_put(v___y_4714_, v___x_4762_);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 0, v___x_4756_);
v___x_4765_ = v___x_4736_;
goto v_reusejp_4764_;
}
else
{
lean_object* v_reuseFailAlloc_4766_; 
v_reuseFailAlloc_4766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4766_, 0, v___x_4756_);
v___x_4765_ = v_reuseFailAlloc_4766_;
goto v_reusejp_4764_;
}
v_reusejp_4764_:
{
return v___x_4765_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2___boxed(lean_object* v_oldTraces_4773_, lean_object* v_data_4774_, lean_object* v_ref_4775_, lean_object* v_msg_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_){
_start:
{
lean_object* v_res_4782_; 
v_res_4782_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(v_oldTraces_4773_, v_data_4774_, v_ref_4775_, v_msg_4776_, v___y_4777_, v___y_4778_, v___y_4779_, v___y_4780_);
lean_dec(v___y_4780_);
lean_dec_ref(v___y_4779_);
lean_dec(v___y_4778_);
lean_dec_ref(v___y_4777_);
return v_res_4782_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1(void){
_start:
{
lean_object* v___x_4784_; lean_object* v___x_4785_; 
v___x_4784_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__0));
v___x_4785_ = l_Lean_stringToMessageData(v___x_4784_);
return v___x_4785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(lean_object* v_cls_4786_, uint8_t v_collapsed_4787_, lean_object* v_tag_4788_, lean_object* v_opts_4789_, uint8_t v_clsEnabled_4790_, lean_object* v_oldTraces_4791_, lean_object* v_msg_4792_, lean_object* v_resStartStop_4793_, lean_object* v___y_4794_, lean_object* v___y_4795_, lean_object* v___y_4796_, lean_object* v___y_4797_){
_start:
{
lean_object* v_fst_4799_; lean_object* v_snd_4800_; lean_object* v___y_4802_; lean_object* v___y_4803_; lean_object* v_data_4804_; lean_object* v_fst_4815_; lean_object* v_snd_4816_; lean_object* v___x_4817_; uint8_t v___x_4818_; lean_object* v___y_4820_; lean_object* v_a_4821_; uint8_t v___y_4836_; double v___y_4868_; 
v_fst_4799_ = lean_ctor_get(v_resStartStop_4793_, 0);
lean_inc(v_fst_4799_);
v_snd_4800_ = lean_ctor_get(v_resStartStop_4793_, 1);
lean_inc(v_snd_4800_);
lean_dec_ref(v_resStartStop_4793_);
v_fst_4815_ = lean_ctor_get(v_snd_4800_, 0);
lean_inc(v_fst_4815_);
v_snd_4816_ = lean_ctor_get(v_snd_4800_, 1);
lean_inc(v_snd_4816_);
lean_dec(v_snd_4800_);
v___x_4817_ = l_Lean_trace_profiler;
v___x_4818_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_opts_4789_, v___x_4817_);
if (v___x_4818_ == 0)
{
v___y_4836_ = v___x_4818_;
goto v___jp_4835_;
}
else
{
lean_object* v___x_4873_; uint8_t v___x_4874_; 
v___x_4873_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4874_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_opts_4789_, v___x_4873_);
if (v___x_4874_ == 0)
{
lean_object* v___x_4875_; lean_object* v___x_4876_; double v___x_4877_; double v___x_4878_; double v___x_4879_; 
v___x_4875_ = l_Lean_trace_profiler_threshold;
v___x_4876_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(v_opts_4789_, v___x_4875_);
v___x_4877_ = lean_float_of_nat(v___x_4876_);
lean_dec(v___x_4876_);
v___x_4878_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4879_ = lean_float_div(v___x_4877_, v___x_4878_);
v___y_4868_ = v___x_4879_;
goto v___jp_4867_;
}
else
{
lean_object* v___x_4880_; lean_object* v___x_4881_; double v___x_4882_; 
v___x_4880_ = l_Lean_trace_profiler_threshold;
v___x_4881_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__5(v_opts_4789_, v___x_4880_);
v___x_4882_ = lean_float_of_nat(v___x_4881_);
lean_dec(v___x_4881_);
v___y_4868_ = v___x_4882_;
goto v___jp_4867_;
}
}
v___jp_4801_:
{
lean_object* v___x_4805_; 
lean_inc(v___y_4802_);
v___x_4805_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__2(v_oldTraces_4791_, v_data_4804_, v___y_4802_, v___y_4803_, v___y_4794_, v___y_4795_, v___y_4796_, v___y_4797_);
if (lean_ptr_tag(v___x_4805_) == 0)
{
lean_object* v___x_4806_; 
lean_dec_ref_known(v___x_4805_, 1);
v___x_4806_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_fst_4799_);
return v___x_4806_;
}
else
{
lean_object* v_a_4807_; lean_object* v___x_4809_; uint8_t v_isShared_4810_; uint8_t v_isSharedCheck_4814_; 
lean_dec(v_fst_4799_);
v_a_4807_ = lean_ctor_get(v___x_4805_, 0);
v_isSharedCheck_4814_ = !lean_is_exclusive(v___x_4805_);
if (v_isSharedCheck_4814_ == 0)
{
v___x_4809_ = v___x_4805_;
v_isShared_4810_ = v_isSharedCheck_4814_;
goto v_resetjp_4808_;
}
else
{
lean_inc(v_a_4807_);
lean_dec(v___x_4805_);
v___x_4809_ = lean_box(0);
v_isShared_4810_ = v_isSharedCheck_4814_;
goto v_resetjp_4808_;
}
v_resetjp_4808_:
{
lean_object* v___x_4812_; 
if (v_isShared_4810_ == 0)
{
v___x_4812_ = v___x_4809_;
goto v_reusejp_4811_;
}
else
{
lean_object* v_reuseFailAlloc_4813_; 
v_reuseFailAlloc_4813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4813_, 0, v_a_4807_);
v___x_4812_ = v_reuseFailAlloc_4813_;
goto v_reusejp_4811_;
}
v_reusejp_4811_:
{
return v___x_4812_;
}
}
}
}
v___jp_4819_:
{
uint8_t v_result_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; double v___x_4825_; lean_object* v_data_4826_; 
v_result_4822_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__4(v_fst_4799_);
v___x_4823_ = lean_box(v_result_4822_);
v___x_4824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4824_, 0, v___x_4823_);
v___x_4825_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4788_);
lean_inc_ref(v___x_4824_);
lean_inc(v_cls_4786_);
v_data_4826_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4826_, 0, v_cls_4786_);
lean_ctor_set(v_data_4826_, 1, v___x_4824_);
lean_ctor_set(v_data_4826_, 2, v_tag_4788_);
lean_ctor_set_float(v_data_4826_, sizeof(void*)*3, v___x_4825_);
lean_ctor_set_float(v_data_4826_, sizeof(void*)*3 + 8, v___x_4825_);
lean_ctor_set_uint8(v_data_4826_, sizeof(void*)*3 + 16, v_collapsed_4787_);
if (v___x_4818_ == 0)
{
lean_dec_ref_known(v___x_4824_, 1);
lean_dec(v_snd_4816_);
lean_dec(v_fst_4815_);
lean_dec_ref(v_tag_4788_);
lean_dec(v_cls_4786_);
v___y_4802_ = v___y_4820_;
v___y_4803_ = v_a_4821_;
v_data_4804_ = v_data_4826_;
goto v___jp_4801_;
}
else
{
lean_object* v_data_4827_; double v___x_4828_; double v___x_4829_; 
lean_dec_ref_known(v_data_4826_, 3);
v_data_4827_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4827_, 0, v_cls_4786_);
lean_ctor_set(v_data_4827_, 1, v___x_4824_);
lean_ctor_set(v_data_4827_, 2, v_tag_4788_);
v___x_4828_ = lean_unbox_float(v_fst_4815_);
lean_dec(v_fst_4815_);
lean_ctor_set_float(v_data_4827_, sizeof(void*)*3, v___x_4828_);
v___x_4829_ = lean_unbox_float(v_snd_4816_);
lean_dec(v_snd_4816_);
lean_ctor_set_float(v_data_4827_, sizeof(void*)*3 + 8, v___x_4829_);
lean_ctor_set_uint8(v_data_4827_, sizeof(void*)*3 + 16, v_collapsed_4787_);
v___y_4802_ = v___y_4820_;
v___y_4803_ = v_a_4821_;
v_data_4804_ = v_data_4827_;
goto v___jp_4801_;
}
}
v___jp_4830_:
{
lean_object* v_ref_4831_; lean_object* v___x_4832_; 
v_ref_4831_ = lean_ctor_get(v___y_4796_, 2);
lean_inc(v___y_4797_);
lean_inc_ref(v___y_4796_);
lean_inc(v___y_4795_);
lean_inc_ref(v___y_4794_);
lean_inc(v_fst_4799_);
v___x_4832_ = lean_apply_6(v_msg_4792_, v_fst_4799_, v___y_4794_, v___y_4795_, v___y_4796_, v___y_4797_, lean_box(0));
if (lean_ptr_tag(v___x_4832_) == 0)
{
lean_object* v_a_4833_; 
v_a_4833_ = lean_ctor_get(v___x_4832_, 0);
lean_inc(v_a_4833_);
lean_dec_ref_known(v___x_4832_, 1);
v___y_4820_ = v_ref_4831_;
v_a_4821_ = v_a_4833_;
goto v___jp_4819_;
}
else
{
lean_object* v___x_4834_; 
lean_dec_ref_known(v___x_4832_, 1);
v___x_4834_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___closed__1);
v___y_4820_ = v_ref_4831_;
v_a_4821_ = v___x_4834_;
goto v___jp_4819_;
}
}
v___jp_4835_:
{
if (v_clsEnabled_4790_ == 0)
{
if (v___y_4836_ == 0)
{
lean_object* v___x_4837_; lean_object* v_traceState_4838_; lean_object* v_env_4839_; lean_object* v_nextMacroScope_4840_; lean_object* v_ngen_4841_; lean_object* v_auxDeclNGen_4842_; lean_object* v_cache_4843_; lean_object* v_recordedDeps_4844_; lean_object* v_messages_4845_; lean_object* v_infoState_4846_; lean_object* v_snapshotTasks_4847_; lean_object* v___x_4849_; uint8_t v_isShared_4850_; uint8_t v_isSharedCheck_4866_; 
lean_dec(v_snd_4816_);
lean_dec(v_fst_4815_);
lean_dec_ref(v_msg_4792_);
lean_dec_ref(v_tag_4788_);
lean_dec(v_cls_4786_);
v___x_4837_ = lean_st_ref_take(v___y_4797_);
v_traceState_4838_ = lean_ctor_get(v___x_4837_, 4);
v_env_4839_ = lean_ctor_get(v___x_4837_, 0);
v_nextMacroScope_4840_ = lean_ctor_get(v___x_4837_, 1);
v_ngen_4841_ = lean_ctor_get(v___x_4837_, 2);
v_auxDeclNGen_4842_ = lean_ctor_get(v___x_4837_, 3);
v_cache_4843_ = lean_ctor_get(v___x_4837_, 5);
v_recordedDeps_4844_ = lean_ctor_get(v___x_4837_, 6);
v_messages_4845_ = lean_ctor_get(v___x_4837_, 7);
v_infoState_4846_ = lean_ctor_get(v___x_4837_, 8);
v_snapshotTasks_4847_ = lean_ctor_get(v___x_4837_, 9);
v_isSharedCheck_4866_ = !lean_is_exclusive(v___x_4837_);
if (v_isSharedCheck_4866_ == 0)
{
v___x_4849_ = v___x_4837_;
v_isShared_4850_ = v_isSharedCheck_4866_;
goto v_resetjp_4848_;
}
else
{
lean_inc(v_snapshotTasks_4847_);
lean_inc(v_infoState_4846_);
lean_inc(v_messages_4845_);
lean_inc(v_recordedDeps_4844_);
lean_inc(v_cache_4843_);
lean_inc(v_traceState_4838_);
lean_inc(v_auxDeclNGen_4842_);
lean_inc(v_ngen_4841_);
lean_inc(v_nextMacroScope_4840_);
lean_inc(v_env_4839_);
lean_dec(v___x_4837_);
v___x_4849_ = lean_box(0);
v_isShared_4850_ = v_isSharedCheck_4866_;
goto v_resetjp_4848_;
}
v_resetjp_4848_:
{
uint64_t v_tid_4851_; lean_object* v_traces_4852_; lean_object* v___x_4854_; uint8_t v_isShared_4855_; uint8_t v_isSharedCheck_4865_; 
v_tid_4851_ = lean_ctor_get_uint64(v_traceState_4838_, sizeof(void*)*1);
v_traces_4852_ = lean_ctor_get(v_traceState_4838_, 0);
v_isSharedCheck_4865_ = !lean_is_exclusive(v_traceState_4838_);
if (v_isSharedCheck_4865_ == 0)
{
v___x_4854_ = v_traceState_4838_;
v_isShared_4855_ = v_isSharedCheck_4865_;
goto v_resetjp_4853_;
}
else
{
lean_inc(v_traces_4852_);
lean_dec(v_traceState_4838_);
v___x_4854_ = lean_box(0);
v_isShared_4855_ = v_isSharedCheck_4865_;
goto v_resetjp_4853_;
}
v_resetjp_4853_:
{
lean_object* v___x_4856_; lean_object* v___x_4858_; 
v___x_4856_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4791_, v_traces_4852_);
lean_dec_ref(v_traces_4852_);
if (v_isShared_4855_ == 0)
{
lean_ctor_set(v___x_4854_, 0, v___x_4856_);
v___x_4858_ = v___x_4854_;
goto v_reusejp_4857_;
}
else
{
lean_object* v_reuseFailAlloc_4864_; 
v_reuseFailAlloc_4864_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4864_, 0, v___x_4856_);
lean_ctor_set_uint64(v_reuseFailAlloc_4864_, sizeof(void*)*1, v_tid_4851_);
v___x_4858_ = v_reuseFailAlloc_4864_;
goto v_reusejp_4857_;
}
v_reusejp_4857_:
{
lean_object* v___x_4860_; 
if (v_isShared_4850_ == 0)
{
lean_ctor_set(v___x_4849_, 4, v___x_4858_);
v___x_4860_ = v___x_4849_;
goto v_reusejp_4859_;
}
else
{
lean_object* v_reuseFailAlloc_4863_; 
v_reuseFailAlloc_4863_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4863_, 0, v_env_4839_);
lean_ctor_set(v_reuseFailAlloc_4863_, 1, v_nextMacroScope_4840_);
lean_ctor_set(v_reuseFailAlloc_4863_, 2, v_ngen_4841_);
lean_ctor_set(v_reuseFailAlloc_4863_, 3, v_auxDeclNGen_4842_);
lean_ctor_set(v_reuseFailAlloc_4863_, 4, v___x_4858_);
lean_ctor_set(v_reuseFailAlloc_4863_, 5, v_cache_4843_);
lean_ctor_set(v_reuseFailAlloc_4863_, 6, v_recordedDeps_4844_);
lean_ctor_set(v_reuseFailAlloc_4863_, 7, v_messages_4845_);
lean_ctor_set(v_reuseFailAlloc_4863_, 8, v_infoState_4846_);
lean_ctor_set(v_reuseFailAlloc_4863_, 9, v_snapshotTasks_4847_);
v___x_4860_ = v_reuseFailAlloc_4863_;
goto v_reusejp_4859_;
}
v_reusejp_4859_:
{
lean_object* v___x_4861_; lean_object* v___x_4862_; 
v___x_4861_ = lean_st_ref_put(v___y_4797_, v___x_4860_);
v___x_4862_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_fst_4799_);
return v___x_4862_;
}
}
}
}
}
else
{
goto v___jp_4830_;
}
}
else
{
goto v___jp_4830_;
}
}
v___jp_4867_:
{
double v___x_4869_; double v___x_4870_; double v___x_4871_; uint8_t v___x_4872_; 
v___x_4869_ = lean_unbox_float(v_snd_4816_);
v___x_4870_ = lean_unbox_float(v_fst_4815_);
v___x_4871_ = lean_float_sub(v___x_4869_, v___x_4870_);
v___x_4872_ = lean_float_decLt(v___y_4868_, v___x_4871_);
v___y_4836_ = v___x_4872_;
goto v___jp_4835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2___boxed(lean_object* v_cls_4883_, lean_object* v_collapsed_4884_, lean_object* v_tag_4885_, lean_object* v_opts_4886_, lean_object* v_clsEnabled_4887_, lean_object* v_oldTraces_4888_, lean_object* v_msg_4889_, lean_object* v_resStartStop_4890_, lean_object* v___y_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_, lean_object* v___y_4894_, lean_object* v___y_4895_){
_start:
{
uint8_t v_collapsed_boxed_4896_; uint8_t v_clsEnabled_boxed_4897_; lean_object* v_res_4898_; 
v_collapsed_boxed_4896_ = lean_unbox(v_collapsed_4884_);
v_clsEnabled_boxed_4897_ = lean_unbox(v_clsEnabled_4887_);
v_res_4898_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(v_cls_4883_, v_collapsed_boxed_4896_, v_tag_4885_, v_opts_4886_, v_clsEnabled_boxed_4897_, v_oldTraces_4888_, v_msg_4889_, v_resStartStop_4890_, v___y_4891_, v___y_4892_, v___y_4893_, v___y_4894_);
lean_dec(v___y_4894_);
lean_dec_ref(v___y_4893_);
lean_dec(v___y_4892_);
lean_dec_ref(v___y_4891_);
lean_dec_ref(v_opts_4886_);
return v_res_4898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__1(lean_object* v___x_4899_, lean_object* v___x_4900_, uint8_t v___x_4901_, lean_object* v___x_4902_, lean_object* v___f_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_){
_start:
{
lean_object* v_toCold_4909_; lean_object* v_options_4910_; uint8_t v_hasTrace_4911_; 
v_toCold_4909_ = lean_ctor_get(v___y_4906_, 0);
v_options_4910_ = lean_ctor_get(v_toCold_4909_, 2);
v_hasTrace_4911_ = lean_ctor_get_uint8(v_options_4910_, sizeof(void*)*1);
if (v_hasTrace_4911_ == 0)
{
lean_object* v___x_4912_; 
lean_dec_ref(v___f_4903_);
lean_dec_ref(v___x_4902_);
lean_dec(v___x_4900_);
v___x_4912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4912_, 0, v___x_4899_);
return v___x_4912_;
}
else
{
lean_object* v_inheritedTraceOptions_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; uint8_t v___x_4916_; 
v_inheritedTraceOptions_4913_ = lean_ctor_get(v_toCold_4909_, 11);
v___x_4914_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__12));
lean_inc(v___x_4900_);
v___x_4915_ = l_Lean_Name_append(v___x_4914_, v___x_4900_);
v___x_4916_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4913_, v_options_4910_, v___x_4915_);
lean_dec(v___x_4915_);
if (v___x_4916_ == 0)
{
lean_object* v___x_4953_; uint8_t v___x_4954_; 
v___x_4953_ = l_Lean_trace_profiler;
v___x_4954_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_options_4910_, v___x_4953_);
if (v___x_4954_ == 0)
{
lean_object* v___x_4955_; 
lean_dec_ref(v___f_4903_);
lean_dec_ref(v___x_4902_);
lean_dec(v___x_4900_);
v___x_4955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4899_);
return v___x_4955_;
}
else
{
goto v___jp_4917_;
}
}
else
{
goto v___jp_4917_;
}
v___jp_4917_:
{
lean_object* v___x_4918_; lean_object* v_a_4919_; lean_object* v___x_4921_; uint8_t v_isShared_4922_; uint8_t v_isSharedCheck_4952_; 
v___x_4918_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_mkAuxTheorem_spec__0___redArg(v___y_4907_);
v_a_4919_ = lean_ctor_get(v___x_4918_, 0);
v_isSharedCheck_4952_ = !lean_is_exclusive(v___x_4918_);
if (v_isSharedCheck_4952_ == 0)
{
v___x_4921_ = v___x_4918_;
v_isShared_4922_ = v_isSharedCheck_4952_;
goto v_resetjp_4920_;
}
else
{
lean_inc(v_a_4919_);
lean_dec(v___x_4918_);
v___x_4921_ = lean_box(0);
v_isShared_4922_ = v_isSharedCheck_4952_;
goto v_resetjp_4920_;
}
v_resetjp_4920_:
{
lean_object* v___x_4923_; uint8_t v___x_4924_; 
v___x_4923_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4924_ = l_Lean_Option_get___at___00Lean_Meta_mkAuxTheorem_spec__1(v_options_4910_, v___x_4923_);
if (v___x_4924_ == 0)
{
lean_object* v___x_4925_; lean_object* v___x_4927_; 
v___x_4925_ = lean_io_mono_nanos_now();
if (v_isShared_4922_ == 0)
{
lean_ctor_set_tag(v___x_4921_, 1);
lean_ctor_set(v___x_4921_, 0, v___x_4899_);
v___x_4927_ = v___x_4921_;
goto v_reusejp_4926_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v___x_4899_);
v___x_4927_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4926_;
}
v_reusejp_4926_:
{
lean_object* v___x_4928_; double v___x_4929_; double v___x_4930_; double v___x_4931_; double v___x_4932_; double v___x_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; lean_object* v___x_4936_; lean_object* v___x_4937_; lean_object* v___x_4938_; 
v___x_4928_ = lean_io_mono_nanos_now();
v___x_4929_ = lean_float_of_nat(v___x_4925_);
lean_dec(v___x_4925_);
v___x_4930_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4931_ = lean_float_div(v___x_4929_, v___x_4930_);
v___x_4932_ = lean_float_of_nat(v___x_4928_);
lean_dec(v___x_4928_);
v___x_4933_ = lean_float_div(v___x_4932_, v___x_4930_);
v___x_4934_ = lean_box_float(v___x_4931_);
v___x_4935_ = lean_box_float(v___x_4933_);
v___x_4936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4936_, 0, v___x_4934_);
lean_ctor_set(v___x_4936_, 1, v___x_4935_);
v___x_4937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4937_, 0, v___x_4927_);
lean_ctor_set(v___x_4937_, 1, v___x_4936_);
v___x_4938_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(v___x_4900_, v___x_4901_, v___x_4902_, v_options_4910_, v___x_4916_, v_a_4919_, v___f_4903_, v___x_4937_, v___y_4904_, v___y_4905_, v___y_4906_, v___y_4907_);
return v___x_4938_;
}
}
else
{
lean_object* v___x_4940_; lean_object* v___x_4942_; 
v___x_4940_ = lean_io_get_num_heartbeats();
if (v_isShared_4922_ == 0)
{
lean_ctor_set_tag(v___x_4921_, 1);
lean_ctor_set(v___x_4921_, 0, v___x_4899_);
v___x_4942_ = v___x_4921_;
goto v_reusejp_4941_;
}
else
{
lean_object* v_reuseFailAlloc_4951_; 
v_reuseFailAlloc_4951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4951_, 0, v___x_4899_);
v___x_4942_ = v_reuseFailAlloc_4951_;
goto v_reusejp_4941_;
}
v_reusejp_4941_:
{
lean_object* v___x_4943_; double v___x_4944_; double v___x_4945_; lean_object* v___x_4946_; lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; lean_object* v___x_4950_; 
v___x_4943_ = lean_io_get_num_heartbeats();
v___x_4944_ = lean_float_of_nat(v___x_4940_);
lean_dec(v___x_4940_);
v___x_4945_ = lean_float_of_nat(v___x_4943_);
lean_dec(v___x_4943_);
v___x_4946_ = lean_box_float(v___x_4944_);
v___x_4947_ = lean_box_float(v___x_4945_);
v___x_4948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4948_, 0, v___x_4946_);
lean_ctor_set(v___x_4948_, 1, v___x_4947_);
v___x_4949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4949_, 0, v___x_4942_);
lean_ctor_set(v___x_4949_, 1, v___x_4948_);
v___x_4950_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2(v___x_4900_, v___x_4901_, v___x_4902_, v_options_4910_, v___x_4916_, v_a_4919_, v___f_4903_, v___x_4949_, v___y_4904_, v___y_4905_, v___y_4906_, v___y_4907_);
return v___x_4950_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___lam__1___boxed(lean_object* v___x_4956_, lean_object* v___x_4957_, lean_object* v___x_4958_, lean_object* v___x_4959_, lean_object* v___f_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_){
_start:
{
uint8_t v___x_7110__boxed_4966_; lean_object* v_res_4967_; 
v___x_7110__boxed_4966_ = lean_unbox(v___x_4958_);
v_res_4967_ = l_Lean_Meta_mkAuxTheorem___lam__1(v___x_4956_, v___x_4957_, v___x_7110__boxed_4966_, v___x_4959_, v___f_4960_, v___y_4961_, v___y_4962_, v___y_4963_, v___y_4964_);
lean_dec(v___y_4964_);
lean_dec_ref(v___y_4963_);
lean_dec(v___y_4962_);
lean_dec_ref(v___y_4961_);
return v_res_4967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem(lean_object* v_type_4976_, lean_object* v_value_4977_, uint8_t v_zetaDelta_4978_, lean_object* v_kind_x3f_4979_, uint8_t v_cache_4980_, lean_object* v_a_4981_, lean_object* v_a_4982_, lean_object* v_a_4983_, lean_object* v_a_4984_){
_start:
{
lean_object* v___x_4986_; lean_object* v___x_4987_; 
v___x_4986_ = l_Lean_instInhabitedExpr;
v___x_4987_ = l_Lean_Meta_Closure_mkValueTypeClosure(v_type_4976_, v_value_4977_, v_zetaDelta_4978_, v_a_4981_, v_a_4982_, v_a_4983_, v_a_4984_);
if (lean_ptr_tag(v___x_4987_) == 0)
{
lean_object* v_a_4988_; lean_object* v_levelParams_4989_; lean_object* v_type_4990_; lean_object* v_value_4991_; lean_object* v_levelArgs_4992_; lean_object* v_exprArgs_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___f_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; uint8_t v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___f_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; 
v_a_4988_ = lean_ctor_get(v___x_4987_, 0);
lean_inc(v_a_4988_);
lean_dec_ref_known(v___x_4987_, 1);
v_levelParams_4989_ = lean_ctor_get(v_a_4988_, 0);
lean_inc_ref(v_levelParams_4989_);
v_type_4990_ = lean_ctor_get(v_a_4988_, 1);
lean_inc_ref(v_type_4990_);
v_value_4991_ = lean_ctor_get(v_a_4988_, 2);
lean_inc_ref(v_value_4991_);
v_levelArgs_4992_ = lean_ctor_get(v_a_4988_, 3);
lean_inc_ref(v_levelArgs_4992_);
v_exprArgs_4993_ = lean_ctor_get(v_a_4988_, 4);
lean_inc_ref(v_exprArgs_4993_);
lean_dec(v_a_4988_);
v___x_4994_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4983_);
v___x_4995_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__0));
v___f_4996_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__1));
v___x_4997_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__3));
v___x_4998_ = lean_unsigned_to_nat(2u);
v___x_4999_ = lean_mk_empty_array_with_capacity(v___x_4998_);
v___x_5000_ = lean_array_push(v___x_4999_, v_type_4990_);
v___x_5001_ = lean_array_push(v___x_5000_, v_value_4991_);
v___x_5002_ = lean_sharecommon_quick(v___x_5001_);
lean_dec_ref(v___x_5001_);
v___x_5003_ = lean_unsigned_to_nat(0u);
v___x_5004_ = lean_array_get(v___x_4986_, v___x_5002_, v___x_5003_);
v___x_5005_ = lean_unsigned_to_nat(1u);
v___x_5006_ = lean_array_get(v___x_4986_, v___x_5002_, v___x_5005_);
lean_dec(v___x_5002_);
v___x_5007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5007_, 0, v___x_5004_);
lean_ctor_set(v___x_5007_, 1, v___x_5006_);
v___x_5008_ = 1;
v___x_5009_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit_spec__6___closed__0));
v___x_5010_ = lean_box(v___x_5008_);
v___f_5011_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxTheorem___lam__1___boxed), 10, 5);
lean_closure_set(v___f_5011_, 0, v___x_5007_);
lean_closure_set(v___f_5011_, 1, v___x_4997_);
lean_closure_set(v___f_5011_, 2, v___x_5010_);
lean_closure_set(v___f_5011_, 3, v___x_5009_);
lean_closure_set(v___f_5011_, 4, v___f_4996_);
v___x_5012_ = lean_box(0);
v___x_5013_ = l_Lean_profileitM___at___00Lean_Meta_mkAuxTheorem_spec__3___redArg(v___x_4995_, v___x_4994_, v___f_5011_, v___x_5012_, v_a_4981_, v_a_4982_, v_a_4983_, v_a_4984_);
lean_dec_ref(v___x_4994_);
if (lean_ptr_tag(v___x_5013_) == 0)
{
lean_object* v_a_5014_; lean_object* v_fst_5015_; lean_object* v_snd_5016_; lean_object* v___x_5017_; uint8_t v___x_5018_; lean_object* v___x_5019_; 
v_a_5014_ = lean_ctor_get(v___x_5013_, 0);
lean_inc(v_a_5014_);
lean_dec_ref_known(v___x_5013_, 1);
v_fst_5015_ = lean_ctor_get(v_a_5014_, 0);
lean_inc(v_fst_5015_);
v_snd_5016_ = lean_ctor_get(v_a_5014_, 1);
lean_inc(v_snd_5016_);
lean_dec(v_a_5014_);
v___x_5017_ = lean_array_to_list(v_levelParams_4989_);
v___x_5018_ = 0;
v___x_5019_ = l_Lean_Meta_mkAuxLemma(v___x_5017_, v_fst_5015_, v_snd_5016_, v_kind_x3f_4979_, v_cache_4980_, v___x_5018_, v___x_5018_, v___x_5018_, v_a_4981_, v_a_4982_, v_a_4983_, v_a_4984_);
if (lean_ptr_tag(v___x_5019_) == 0)
{
lean_object* v_a_5020_; lean_object* v___x_5022_; uint8_t v_isShared_5023_; uint8_t v_isSharedCheck_5030_; 
v_a_5020_ = lean_ctor_get(v___x_5019_, 0);
v_isSharedCheck_5030_ = !lean_is_exclusive(v___x_5019_);
if (v_isSharedCheck_5030_ == 0)
{
v___x_5022_ = v___x_5019_;
v_isShared_5023_ = v_isSharedCheck_5030_;
goto v_resetjp_5021_;
}
else
{
lean_inc(v_a_5020_);
lean_dec(v___x_5019_);
v___x_5022_ = lean_box(0);
v_isShared_5023_ = v_isSharedCheck_5030_;
goto v_resetjp_5021_;
}
v_resetjp_5021_:
{
lean_object* v___x_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5028_; 
v___x_5024_ = lean_array_to_list(v_levelArgs_4992_);
v___x_5025_ = l_Lean_mkConst(v_a_5020_, v___x_5024_);
v___x_5026_ = l_Lean_mkAppN(v___x_5025_, v_exprArgs_4993_);
lean_dec_ref(v_exprArgs_4993_);
if (v_isShared_5023_ == 0)
{
lean_ctor_set(v___x_5022_, 0, v___x_5026_);
v___x_5028_ = v___x_5022_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v___x_5026_);
v___x_5028_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
return v___x_5028_;
}
}
}
else
{
lean_object* v_a_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5038_; 
lean_dec_ref(v_exprArgs_4993_);
lean_dec_ref(v_levelArgs_4992_);
v_a_5031_ = lean_ctor_get(v___x_5019_, 0);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_5019_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5033_ = v___x_5019_;
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_a_5031_);
lean_dec(v___x_5019_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v___x_5036_; 
if (v_isShared_5034_ == 0)
{
v___x_5036_ = v___x_5033_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_a_5031_);
v___x_5036_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
return v___x_5036_;
}
}
}
}
else
{
lean_object* v_a_5039_; lean_object* v___x_5041_; uint8_t v_isShared_5042_; uint8_t v_isSharedCheck_5046_; 
lean_dec_ref(v_exprArgs_4993_);
lean_dec_ref(v_levelArgs_4992_);
lean_dec_ref(v_levelParams_4989_);
lean_dec(v_kind_x3f_4979_);
v_a_5039_ = lean_ctor_get(v___x_5013_, 0);
v_isSharedCheck_5046_ = !lean_is_exclusive(v___x_5013_);
if (v_isSharedCheck_5046_ == 0)
{
v___x_5041_ = v___x_5013_;
v_isShared_5042_ = v_isSharedCheck_5046_;
goto v_resetjp_5040_;
}
else
{
lean_inc(v_a_5039_);
lean_dec(v___x_5013_);
v___x_5041_ = lean_box(0);
v_isShared_5042_ = v_isSharedCheck_5046_;
goto v_resetjp_5040_;
}
v_resetjp_5040_:
{
lean_object* v___x_5044_; 
if (v_isShared_5042_ == 0)
{
v___x_5044_ = v___x_5041_;
goto v_reusejp_5043_;
}
else
{
lean_object* v_reuseFailAlloc_5045_; 
v_reuseFailAlloc_5045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5045_, 0, v_a_5039_);
v___x_5044_ = v_reuseFailAlloc_5045_;
goto v_reusejp_5043_;
}
v_reusejp_5043_:
{
return v___x_5044_;
}
}
}
}
else
{
lean_object* v_a_5047_; lean_object* v___x_5049_; uint8_t v_isShared_5050_; uint8_t v_isSharedCheck_5054_; 
lean_dec(v_kind_x3f_4979_);
v_a_5047_ = lean_ctor_get(v___x_4987_, 0);
v_isSharedCheck_5054_ = !lean_is_exclusive(v___x_4987_);
if (v_isSharedCheck_5054_ == 0)
{
v___x_5049_ = v___x_4987_;
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
else
{
lean_inc(v_a_5047_);
lean_dec(v___x_4987_);
v___x_5049_ = lean_box(0);
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
v_resetjp_5048_:
{
lean_object* v___x_5052_; 
if (v_isShared_5050_ == 0)
{
v___x_5052_ = v___x_5049_;
goto v_reusejp_5051_;
}
else
{
lean_object* v_reuseFailAlloc_5053_; 
v_reuseFailAlloc_5053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5053_, 0, v_a_5047_);
v___x_5052_ = v_reuseFailAlloc_5053_;
goto v_reusejp_5051_;
}
v_reusejp_5051_:
{
return v___x_5052_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAuxTheorem___boxed(lean_object* v_type_5055_, lean_object* v_value_5056_, lean_object* v_zetaDelta_5057_, lean_object* v_kind_x3f_5058_, lean_object* v_cache_5059_, lean_object* v_a_5060_, lean_object* v_a_5061_, lean_object* v_a_5062_, lean_object* v_a_5063_, lean_object* v_a_5064_){
_start:
{
uint8_t v_zetaDelta_boxed_5065_; uint8_t v_cache_boxed_5066_; lean_object* v_res_5067_; 
v_zetaDelta_boxed_5065_ = lean_unbox(v_zetaDelta_5057_);
v_cache_boxed_5066_ = lean_unbox(v_cache_5059_);
v_res_5067_ = l_Lean_Meta_mkAuxTheorem(v_type_5055_, v_value_5056_, v_zetaDelta_boxed_5065_, v_kind_x3f_5058_, v_cache_boxed_5066_, v_a_5060_, v_a_5061_, v_a_5062_, v_a_5063_);
lean_dec(v_a_5063_);
lean_dec_ref(v_a_5062_);
lean_dec(v_a_5061_);
lean_dec_ref(v_a_5060_);
return v_res_5067_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3(lean_object* v_00_u03b1_5068_, lean_object* v_x_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_){
_start:
{
lean_object* v___x_5075_; 
v___x_5075_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___redArg(v_x_5069_);
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3___boxed(lean_object* v_00_u03b1_5076_, lean_object* v_x_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_){
_start:
{
lean_object* v_res_5083_; 
v_res_5083_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_mkAuxTheorem_spec__2_spec__3(v_00_u03b1_5076_, v_x_5077_, v___y_5078_, v___y_5079_, v___y_5080_, v___y_5081_);
lean_dec(v___y_5081_);
lean_dec_ref(v___y_5080_);
lean_dec(v___y_5079_);
lean_dec_ref(v___y_5078_);
return v_res_5083_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5124_; lean_object* v___x_5125_; lean_object* v___x_5126_; 
v___x_5124_ = lean_unsigned_to_nat(3854626128u);
v___x_5125_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_));
v___x_5126_ = l_Lean_Name_num___override(v___x_5125_, v___x_5124_);
return v___x_5126_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; 
v___x_5128_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_));
v___x_5129_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_5130_ = l_Lean_Name_str___override(v___x_5129_, v___x_5128_);
return v___x_5130_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; 
v___x_5132_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_));
v___x_5133_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_5134_ = l_Lean_Name_str___override(v___x_5133_, v___x_5132_);
return v___x_5134_;
}
}
static lean_object* _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; 
v___x_5135_ = lean_unsigned_to_nat(2u);
v___x_5136_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_5137_ = l_Lean_Name_num___override(v___x_5136_, v___x_5135_);
return v___x_5137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5139_; uint8_t v___x_5140_; lean_object* v___x_5141_; lean_object* v___x_5142_; 
v___x_5139_ = ((lean_object*)(l___private_Lean_Meta_Closure_0__Lean_Meta_Closure_sortDecls_visit___closed__10));
v___x_5140_ = 0;
v___x_5141_ = lean_obj_once(&l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_, &l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Closure_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_);
v___x_5142_ = l_Lean_registerTraceClass(v___x_5139_, v___x_5140_, v___x_5141_);
if (lean_ptr_tag(v___x_5142_) == 0)
{
lean_object* v___x_5143_; lean_object* v___x_5144_; 
lean_dec_ref_known(v___x_5142_, 1);
v___x_5143_ = ((lean_object*)(l_Lean_Meta_mkAuxTheorem___closed__3));
v___x_5144_ = l_Lean_registerTraceClass(v___x_5143_, v___x_5140_, v___x_5141_);
return v___x_5144_;
}
else
{
return v___x_5142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2____boxed(lean_object* v_a_5145_){
_start:
{
lean_object* v_res_5146_; 
v_res_5146_ = l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_();
return v_res_5146_;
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
res = l___private_Lean_Meta_Closure_0__Lean_Meta_initFn_00___x40_Lean_Meta_Closure_3854626128____hygCtx___hyg_2_();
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
