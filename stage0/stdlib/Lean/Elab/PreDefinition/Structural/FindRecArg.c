// Lean compiler output
// Module: Lean.Elab.PreDefinition.Structural.FindRecArg
// Imports: public import Lean.Elab.PreDefinition.TerminationMeasure public import Lean.Elab.PreDefinition.Structural.Basic public import Lean.Elab.PreDefinition.Structural.RecArgInfo import Init.Omega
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
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Structural_IndGroupInst_nestedTypeFormers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Elab_Structural_IndGroupInst_isDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInfo_numMotives(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInst_toMessageData(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInfo_brecOnName(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_andList(lean_object*);
extern lean_object* l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
struct lean_results_1 l_Lean_Elab_TerminationMeasure_structuralArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInfo_ofInductiveVal(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFVarLocalDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
uint8_t l_Lean_Elab_FixedParamPerm_isFixed(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInst_isDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_prettyParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Elab_Structural_prettyParam___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_prettyParam___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_prettyParam___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_prettyParam___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyRecArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyRecArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyRecArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyRecArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Structural_prettyParameterSet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_prettyParameterSet___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_prettyParameterSet___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_prettyParameterSet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "parameters "};
static const lean_object* l_Lean_Elab_Structural_prettyParameterSet___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_prettyParameterSet___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Structural_prettyParameterSet___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_prettyParameterSet___closed__2;
static const lean_string_object l_Lean_Elab_Structural_prettyParameterSet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "parameter "};
static const lean_object* l_Lean_Elab_Structural_prettyParameterSet___closed__3 = (const lean_object*)&l_Lean_Elab_Structural_prettyParameterSet___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Structural_prettyParameterSet___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_prettyParameterSet___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyParameterSet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyParameterSet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__1(lean_object*);
static const lean_closure_object l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "Lean.Elab.PreDefinition.Structural.FindRecArg"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Elab.Structural.getRecArgInfo"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_getRecArgInfo_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_getRecArgInfo_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "its type is not an inductive"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__1;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "its type "};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__3;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = " is an inductive family and indices are not pairwise distinct"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__5;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "{indInfo.name} not in {indInfo.all}"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__6 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__7;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "its type is an inductive datatype"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__8 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__9;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "\nand the datatype parameter"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__10 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__11;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "\ndepends on the function parameter"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__12 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__13;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "\nwhich is not fixed."};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__14 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__14_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__15;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " is an inductive family"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__16 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__16_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__17;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nand index"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__18 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__18_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__19;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "\ndepends on the non index"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__20 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__20_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__21;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = " is an inductive family and indices are not variables"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__22 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__22_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__23;
static const lean_array_object l_Lean_Elab_Structural_getRecArgInfo___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__24 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__24_value;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "it is a let-binding"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__25 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__25_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__26;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "assertion violation: fixedParamPerm.size = xs.size\n  "};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__27 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__27_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__28;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "the index #"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__29 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__29_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__30;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " exceeds "};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__31 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__31_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__32;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = ", the number of parameters"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__33 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__33_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__34;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfo___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "it is unchanged in the recursive calls"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__35 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfo___closed__35_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfo___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfo___closed__36;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfos___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Not considering parameter "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__4_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__4_value)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__5_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__5_value)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "cannot use specified measure for structural recursion:"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__1;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__2;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3;
static const lean_array_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__5;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__6 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__6_value;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__7 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__7_value;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structural"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__8 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__6_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__7_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__8_value),LEAN_SCALAR_PTR_LITERAL(117, 73, 239, 7, 229, 151, 237, 199)}};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9_value;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__10 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__10_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__11 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__11_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12;
static const lean_string_object l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "getRecArgInfos report: "};
static const lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__13 = (const lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__13_value;
static lean_once_cell_t l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfos___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Structural_nonIndicesFirst___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_nonIndicesFirst___closed__0;
static lean_once_cell_t l_Lean_Elab_Structural_nonIndicesFirst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_nonIndicesFirst___closed__1;
static const lean_ctor_object l_Lean_Elab_Structural_nonIndicesFirst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4_value),((lean_object*)&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4_value)}};
static const lean_object* l_Lean_Elab_Structural_nonIndicesFirst___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_nonIndicesFirst___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_nonIndicesFirst(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_nonIndicesFirst___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__3(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_inductiveGroups_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_inductiveGroups_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Structural_inductiveGroups___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Structural_IndGroupInst_isDefEq___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Structural_inductiveGroups___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_inductiveGroups___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_inductiveGroups(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inductiveGroups___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Elab.Structural.argsInGroup"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3(uint8_t, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_argsInGroup(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_argsInGroup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_maxCombinationSize;
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_findRecArgCandidates_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_findRecArgCandidates_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Skipping arguments of type "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ", as "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " has no compatible argument.\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "Too many possible combinations of parameters of type "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " (or "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__9_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 87, .m_capacity = 87, .m_length = 86, .m_data = "please indicate the recursive argument explicitly using `termination_by structural`).\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__11_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Structural_findRecArgCandidates___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_findRecArgCandidates___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "no parameters suitable for structural recursion"};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Structural_findRecArgCandidates___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__1_value)}};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Structural_findRecArgCandidates___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__2_value)}};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__3 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__3_value;
static const lean_string_object l_Lean_Elab_Structural_findRecArgCandidates___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "inductive groups: "};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Structural_findRecArgCandidates___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__5;
static const lean_array_object l_Lean_Elab_Structural_findRecArgCandidates___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__6 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__6_value;
static const lean_string_object l_Lean_Elab_Structural_findRecArgCandidates___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "recArgInfos:"};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__7 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Structural_findRecArgCandidates___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__8;
static const lean_ctor_object l_Lean_Elab_Structural_findRecArgCandidates___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Structural_findRecArgCandidates___closed__9 = (const lean_object*)&l_Lean_Elab_Structural_findRecArgCandidates___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_findRecArgCandidates(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_findRecArgCandidates___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "the type "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = " does not have a `.brecOn` recursor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Cannot use "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__1;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_tryCandidates___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "failed to infer structural recursion:\n"};
static const lean_object* l_Lean_Elab_Structural_tryCandidates___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_tryCandidates___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_tryCandidates___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_tryCandidates___redArg___closed__1;
static const lean_string_object l_Lean_Elab_Structural_tryCandidates___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "tryCandidates:\n"};
static const lean_object* l_Lean_Elab_Structural_tryCandidates___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_tryCandidates___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Structural_tryCandidates___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_tryCandidates___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_tryCandidates___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_tryCandidates___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_tryCandidates(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_tryCandidates___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_prettyParam___closed__1(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = ((lean_object*)(l_Lean_Elab_Structural_prettyParam___closed__0));
v___x_28_ = l_Lean_stringToMessageData(v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyParam(lean_object* v_xs_29_, lean_object* v_i_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v___x_36_; lean_object* v_x_37_; lean_object* v___x_38_; lean_object* v___y_39_; uint8_t v___y_40_; 
v___x_36_ = l_Lean_instInhabitedExpr;
v_x_37_ = lean_array_get_borrowed(v___x_36_, v_xs_29_, v_i_30_);
v___x_38_ = l_Lean_Expr_fvarId_x21(v_x_37_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_38_, v_a_31_, v_a_33_, v_a_34_);
v___y_39_ = _res.v0;
v___y_40_ = _res.v1;
}
if (v___y_40_ == 0)
{
uint8_t v___x_41_; 
v___x_41_ = l_Lean_Name_hasMacroScopes(v___y_39_);
lean_dec(v___y_39_);
if (v___x_41_ == 0)
{
lean_object* v___x_42_; 
lean_inc(v_x_37_);
v___x_42_ = l_Lean_MessageData_ofExpr(v_x_37_);
return l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(v___x_42_, v_a_31_, v_a_32_, v_a_33_, v_a_34_);
}
else
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_45_ = lean_obj_once(&l_Lean_Elab_Structural_prettyParam___closed__1, &l_Lean_Elab_Structural_prettyParam___closed__1_once, _init_l_Lean_Elab_Structural_prettyParam___closed__1);
v___x_46_ = lean_unsigned_to_nat(1u);
v___x_47_ = lean_nat_add(v_i_30_, v___x_46_);
v___x_48_ = l_Nat_reprFast(v___x_47_);
lean_dec(v___x_47_);
v___x_49_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
v___x_50_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
v___x_51_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_45_);
lean_ctor_set(v___x_51_, 1, v___x_50_);
return l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(v___x_51_, v_a_31_, v_a_32_, v_a_33_, v_a_34_);
}
}
else
{
uint8_t v_tag_54_; 
v_tag_54_ = 1;
struct lean_results_1 _res = {v___y_39_, v_tag_54_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyParam___boxed(lean_object* v_xs_55_, lean_object* v_i_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyParam(v_xs_55_, v_i_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
v_res_62_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_62_, 0, _res.v0);
}
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec(v_i_56_);
lean_dec_ref(v_xs_55_);
return v_res_62_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___lam__0(lean_object* v_k_63_, lean_object* v_b_64_, lean_object* v_c_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v___x_71_; 
lean_inc(v___y_69_);
lean_inc_ref(v___y_68_);
lean_inc(v___y_67_);
lean_inc_ref(v___y_66_);
v___x_71_ = lean_apply_7(v_k_63_, v_b_64_, v_c_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_71_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_71_);
lean_dec_ref(v___x_71_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___lam__0___boxed(lean_object* v_k_72_, lean_object* v_b_73_, lean_object* v_c_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___lam__0(v_k_72_, v_b_73_, v_c_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(lean_object* v_e_81_, lean_object* v_k_82_, uint8_t v_cleanupAnnotations_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
lean_object* v___f_89_; uint8_t v___x_90_; uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___y_93_; uint8_t v___y_94_; 
v___f_89_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_89_, 0, v_k_82_);
v___x_90_ = 1;
v___x_91_ = 0;
v___x_92_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_81_, v___x_90_, v___x_91_, v___x_90_, v___x_91_, v___x_92_, v___f_89_, v_cleanupAnnotations_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
uint8_t v_tag_95_; 
v_tag_95_ = 0;
struct lean_results_1 _res = {v___y_93_, v_tag_95_};
return _res;
}
else
{
uint8_t v_tag_96_; 
v_tag_96_ = 1;
struct lean_results_1 _res = {v___y_93_, v_tag_96_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg___boxed(lean_object* v_e_97_, lean_object* v_k_98_, lean_object* v_cleanupAnnotations_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_105_; lean_object* v_res_106_; 
v_cleanupAnnotations_boxed_105_ = lean_unbox(v_cleanupAnnotations_99_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(v_e_97_, v_k_98_, v_cleanupAnnotations_boxed_105_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0(lean_object* v_00_u03b1_107_, lean_object* v_e_108_, lean_object* v_k_109_, uint8_t v_cleanupAnnotations_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(v_e_108_, v_k_109_, v_cleanupAnnotations_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___boxed(lean_object* v_00_u03b1_118_, lean_object* v_e_119_, lean_object* v_k_120_, lean_object* v_cleanupAnnotations_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_127_; lean_object* v_res_128_; 
v_cleanupAnnotations_boxed_127_ = lean_unbox(v_cleanupAnnotations_121_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0(v_00_u03b1_118_, v_e_119_, v_k_120_, v_cleanupAnnotations_boxed_127_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyRecArg___lam__0(lean_object* v_recArgInfo_129_, lean_object* v_xs_130_, lean_object* v_ys_131_, lean_object* v_x_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_fixedParamPerm_138_; lean_object* v_recArgPos_139_; lean_object* v___x_140_; lean_object* v___y_141_; uint8_t v___y_142_; 
v_fixedParamPerm_138_ = lean_ctor_get(v_recArgInfo_129_, 1);
lean_inc_ref(v_fixedParamPerm_138_);
v_recArgPos_139_ = lean_ctor_get(v_recArgInfo_129_, 2);
lean_inc(v_recArgPos_139_);
lean_dec_ref(v_recArgInfo_129_);
v___x_140_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_fixedParamPerm_138_, v_xs_130_, v_ys_131_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyParam(v___x_140_, v_recArgPos_139_, v___y_133_, v___y_134_, v___y_135_, v___y_136_);
v___y_141_ = _res.v0;
v___y_142_ = _res.v1;
}
lean_dec(v_recArgPos_139_);
lean_dec_ref(v___x_140_);
struct lean_results_1 _res = {v___y_141_, v___y_142_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyRecArg___lam__0___boxed(lean_object* v_recArgInfo_143_, lean_object* v_xs_144_, lean_object* v_ys_145_, lean_object* v_x_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyRecArg___lam__0(v_recArgInfo_143_, v_xs_144_, v_ys_145_, v_x_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_);
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
lean_dec(v___y_150_);
lean_dec_ref(v___y_149_);
lean_dec(v___y_148_);
lean_dec_ref(v___y_147_);
lean_dec_ref(v_x_146_);
lean_dec_ref(v_xs_144_);
return v_res_152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyRecArg(lean_object* v_xs_153_, lean_object* v_value_154_, lean_object* v_recArgInfo_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v___f_161_; uint8_t v___x_162_; 
v___f_161_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_prettyRecArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_161_, 0, v_recArgInfo_155_);
lean_closure_set(v___f_161_, 1, v_xs_153_);
v___x_162_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(v_value_154_, v___f_161_, v___x_162_, v_a_156_, v_a_157_, v_a_158_, v_a_159_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyRecArg___boxed(lean_object* v_xs_165_, lean_object* v_value_166_, lean_object* v_recArgInfo_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyRecArg(v_xs_165_, v_value_166_, v_recArgInfo_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
return v_res_173_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_175_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__0));
v___x_176_ = l_Lean_stringToMessageData(v___x_175_);
return v___x_176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0(lean_object* v_xs_177_, lean_object* v_as_178_, size_t v_sz_179_, size_t v_i_180_, lean_object* v_b_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
uint8_t v___x_187_; 
v___x_187_ = lean_usize_dec_lt(v_i_180_, v_sz_179_);
if (v___x_187_ == 0)
{
uint8_t v_tag_188_; 
lean_dec_ref(v_xs_177_);
v_tag_188_ = 0;
struct lean_results_1 _res = {v_b_181_, v_tag_188_};
return _res;
}
else
{
lean_object* v_snd_189_; lean_object* v_snd_190_; lean_object* v_fst_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_267_; 
v_snd_189_ = lean_ctor_get(v_b_181_, 1);
lean_inc(v_snd_189_);
v_snd_190_ = lean_ctor_get(v_snd_189_, 1);
lean_inc(v_snd_190_);
v_fst_191_ = lean_ctor_get(v_b_181_, 0);
v_isSharedCheck_267_ = !lean_is_exclusive(v_b_181_);
if (v_isSharedCheck_267_ == 0)
{
lean_object* v_unused_268_; 
v_unused_268_ = lean_ctor_get(v_b_181_, 1);
lean_dec(v_unused_268_);
v___x_193_ = v_b_181_;
v_isShared_194_ = v_isSharedCheck_267_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_fst_191_);
lean_dec(v_b_181_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_267_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v_fst_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_265_; 
v_fst_195_ = lean_ctor_get(v_snd_189_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v_snd_189_);
if (v_isSharedCheck_265_ == 0)
{
lean_object* v_unused_266_; 
v_unused_266_ = lean_ctor_get(v_snd_189_, 1);
lean_dec(v_unused_266_);
v___x_197_ = v_snd_189_;
v_isShared_198_ = v_isSharedCheck_265_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_fst_195_);
lean_dec(v_snd_189_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_265_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v_array_199_; lean_object* v_start_200_; lean_object* v_stop_201_; uint8_t v___x_202_; 
v_array_199_ = lean_ctor_get(v_snd_190_, 0);
v_start_200_ = lean_ctor_get(v_snd_190_, 1);
v_stop_201_ = lean_ctor_get(v_snd_190_, 2);
v___x_202_ = lean_nat_dec_lt(v_start_200_, v_stop_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_204_; 
lean_dec_ref(v_xs_177_);
if (v_isShared_198_ == 0)
{
v___x_204_ = v___x_197_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_fst_195_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_snd_190_);
v___x_204_ = v_reuseFailAlloc_209_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_206_; 
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 1, v___x_204_);
v___x_206_ = v___x_193_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v_fst_191_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v___x_204_);
v___x_206_ = v_reuseFailAlloc_208_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
uint8_t v_tag_207_; 
v_tag_207_ = 0;
struct lean_results_1 _res = {v___x_206_, v_tag_207_};
return _res;
}
}
}
else
{
lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_261_; 
lean_inc(v_stop_201_);
lean_inc(v_start_200_);
lean_inc_ref(v_array_199_);
v_isSharedCheck_261_ = !lean_is_exclusive(v_snd_190_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; lean_object* v_unused_264_; 
v_unused_262_ = lean_ctor_get(v_snd_190_, 2);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_snd_190_, 1);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_snd_190_, 0);
lean_dec(v_unused_264_);
v___x_211_ = v_snd_190_;
v_isShared_212_ = v_isSharedCheck_261_;
goto v_resetjp_210_;
}
else
{
lean_dec(v_snd_190_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_261_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v_array_213_; lean_object* v_start_214_; lean_object* v_stop_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_220_; 
v_array_213_ = lean_ctor_get(v_fst_195_, 0);
v_start_214_ = lean_ctor_get(v_fst_195_, 1);
v_stop_215_ = lean_ctor_get(v_fst_195_, 2);
v___x_216_ = lean_array_fget(v_array_199_, v_start_200_);
v___x_217_ = lean_unsigned_to_nat(1u);
v___x_218_ = lean_nat_add(v_start_200_, v___x_217_);
lean_dec(v_start_200_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 1, v___x_218_);
v___x_220_ = v___x_211_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_array_199_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v___x_218_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_stop_201_);
v___x_220_ = v_reuseFailAlloc_260_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
uint8_t v___x_221_; 
v___x_221_ = lean_nat_dec_lt(v_start_214_, v_stop_215_);
if (v___x_221_ == 0)
{
lean_object* v___x_223_; 
lean_dec(v___x_216_);
lean_dec_ref(v_xs_177_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 1, v___x_220_);
v___x_223_ = v___x_197_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v_fst_195_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v___x_220_);
v___x_223_ = v_reuseFailAlloc_228_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
lean_object* v___x_225_; 
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 1, v___x_223_);
v___x_225_ = v___x_193_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_fst_191_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v___x_223_);
v___x_225_ = v_reuseFailAlloc_227_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
uint8_t v_tag_226_; 
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
}
}
else
{
lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_256_; 
lean_inc(v_stop_215_);
lean_inc(v_start_214_);
lean_inc_ref(v_array_213_);
v_isSharedCheck_256_ = !lean_is_exclusive(v_fst_195_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; lean_object* v_unused_258_; lean_object* v_unused_259_; 
v_unused_257_ = lean_ctor_get(v_fst_195_, 2);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_fst_195_, 1);
lean_dec(v_unused_258_);
v_unused_259_ = lean_ctor_get(v_fst_195_, 0);
lean_dec(v_unused_259_);
v___x_230_ = v_fst_195_;
v_isShared_231_ = v_isSharedCheck_256_;
goto v_resetjp_229_;
}
else
{
lean_dec(v_fst_195_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_256_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v_a_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v_a_232_ = lean_array_uget_borrowed(v_as_178_, v_i_180_);
v___x_233_ = lean_array_fget(v_array_213_, v_start_214_);
v___x_234_ = lean_nat_add(v_start_214_, v___x_217_);
lean_dec(v_start_214_);
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 1, v___x_234_);
v___x_236_ = v___x_230_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_array_213_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_stop_215_);
v___x_236_ = v_reuseFailAlloc_255_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___y_237_; uint8_t v___y_238_; 
lean_inc_ref(v_xs_177_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyRecArg(v_xs_177_, v___x_233_, v___x_216_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_239_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1);
v___x_240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_240_, 0, v___y_237_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
lean_inc(v_a_232_);
v___x_241_ = l_Lean_MessageData_ofName(v_a_232_);
v___x_242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_240_);
lean_ctor_set(v___x_242_, 1, v___x_241_);
v___x_243_ = lean_array_push(v_fst_191_, v___x_242_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 1, v___x_220_);
lean_ctor_set(v___x_197_, 0, v___x_236_);
v___x_245_ = v___x_197_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v___x_220_);
v___x_245_ = v_reuseFailAlloc_253_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
lean_object* v___x_247_; 
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 1, v___x_245_);
lean_ctor_set(v___x_193_, 0, v___x_243_);
v___x_247_ = v___x_193_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v___x_245_);
v___x_247_ = v_reuseFailAlloc_252_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
size_t v___x_248_; size_t v___x_249_; 
v___x_248_ = ((size_t)1ULL);
v___x_249_ = lean_usize_add(v_i_180_, v___x_248_);
v_i_180_ = v___x_249_;
v_b_181_ = v___x_247_;
goto _start;
}
}
}
else
{
uint8_t v_tag_254_; 
lean_dec_ref(v___x_236_);
lean_dec_ref(v___x_220_);
lean_del_object(v___x_197_);
lean_del_object(v___x_193_);
lean_dec(v_fst_191_);
lean_dec_ref(v_xs_177_);
v_tag_254_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_254_};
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
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___boxed(lean_object* v_xs_269_, lean_object* v_as_270_, lean_object* v_sz_271_, lean_object* v_i_272_, lean_object* v_b_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_){
_start:
{
size_t v_sz_boxed_279_; size_t v_i_boxed_280_; lean_object* v_res_281_; 
v_sz_boxed_279_ = lean_unbox_usize(v_sz_271_);
lean_dec(v_sz_271_);
v_i_boxed_280_ = lean_unbox_usize(v_i_272_);
lean_dec(v_i_272_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0(v_xs_269_, v_as_270_, v_sz_boxed_279_, v_i_boxed_280_, v_b_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v___y_277_);
lean_dec_ref(v___y_276_);
lean_dec(v___y_275_);
lean_dec_ref(v___y_274_);
lean_dec_ref(v_as_270_);
return v_res_281_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_prettyParameterSet___closed__2(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = ((lean_object*)(l_Lean_Elab_Structural_prettyParameterSet___closed__1));
v___x_286_ = l_Lean_stringToMessageData(v___x_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_prettyParameterSet___closed__4(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = ((lean_object*)(l_Lean_Elab_Structural_prettyParameterSet___closed__3));
v___x_289_ = l_Lean_stringToMessageData(v___x_288_);
return v___x_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_prettyParameterSet(lean_object* v_fnNames_290_, lean_object* v_xs_291_, lean_object* v_values_292_, lean_object* v_recArgInfos_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_299_ = lean_array_get_size(v_fnNames_290_);
v___x_300_ = lean_unsigned_to_nat(1u);
v___x_301_ = lean_nat_dec_eq(v___x_299_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; lean_object* v_l_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; size_t v_sz_310_; size_t v___x_311_; lean_object* v___y_312_; uint8_t v___y_313_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v_l_303_ = ((lean_object*)(l_Lean_Elab_Structural_prettyParameterSet___closed__0));
v___x_304_ = lean_array_get_size(v_values_292_);
v___x_305_ = l_Array_toSubarray___redArg(v_values_292_, v___x_302_, v___x_304_);
v___x_306_ = lean_array_get_size(v_recArgInfos_293_);
v___x_307_ = l_Array_toSubarray___redArg(v_recArgInfos_293_, v___x_302_, v___x_306_);
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_305_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v_l_303_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
v_sz_310_ = lean_array_size(v_fnNames_290_);
v___x_311_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0(v_xs_291_, v_fnNames_290_, v_sz_310_, v___x_311_, v___x_309_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
v___y_312_ = _res.v0;
v___y_313_ = _res.v1;
}
if (v___y_313_ == 0)
{
lean_object* v_fst_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_325_; 
v_fst_314_ = lean_ctor_get(v___y_312_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v___y_312_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; 
v_unused_326_ = lean_ctor_get(v___y_312_, 1);
lean_dec(v_unused_326_);
v___x_316_ = v___y_312_;
v_isShared_317_ = v_isSharedCheck_325_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_fst_314_);
lean_dec(v___y_312_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_325_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_322_; 
v___x_318_ = lean_obj_once(&l_Lean_Elab_Structural_prettyParameterSet___closed__2, &l_Lean_Elab_Structural_prettyParameterSet___closed__2_once, _init_l_Lean_Elab_Structural_prettyParameterSet___closed__2);
v___x_319_ = lean_array_to_list(v_fst_314_);
v___x_320_ = l_Lean_MessageData_andList(v___x_319_);
if (v_isShared_317_ == 0)
{
lean_ctor_set_tag(v___x_316_, 8);
lean_ctor_set(v___x_316_, 1, v___x_320_);
lean_ctor_set(v___x_316_, 0, v___x_318_);
v___x_322_ = v___x_316_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v___x_320_);
v___x_322_ = v_reuseFailAlloc_324_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
uint8_t v_tag_323_; 
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
}
else
{
uint8_t v_tag_327_; 
v_tag_327_ = 1;
struct lean_results_1 _res = {v___y_312_, v_tag_327_};
return _res;
}
}
else
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___y_333_; uint8_t v___y_334_; 
v___x_328_ = l_Lean_instInhabitedExpr;
v___x_329_ = l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
v___x_330_ = lean_unsigned_to_nat(0u);
v___x_331_ = lean_array_get(v___x_328_, v_values_292_, v___x_330_);
lean_dec_ref(v_values_292_);
v___x_332_ = lean_array_get(v___x_329_, v_recArgInfos_293_, v___x_330_);
lean_dec_ref(v_recArgInfos_293_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyRecArg(v_xs_291_, v___x_331_, v___x_332_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
v___y_333_ = _res.v0;
v___y_334_ = _res.v1;
}
if (v___y_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v_tag_337_; 
v___x_335_ = lean_obj_once(&l_Lean_Elab_Structural_prettyParameterSet___closed__4, &l_Lean_Elab_Structural_prettyParameterSet___closed__4_once, _init_l_Lean_Elab_Structural_prettyParameterSet___closed__4);
v___x_336_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
lean_ctor_set(v___x_336_, 1, v___y_333_);
v_tag_337_ = 0;
struct lean_results_1 _res = {v___x_336_, v_tag_337_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_333_, v___y_334_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_prettyParameterSet___boxed(lean_object* v_fnNames_338_, lean_object* v_xs_339_, lean_object* v_values_340_, lean_object* v_recArgInfos_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyParameterSet(v_fnNames_338_, v_xs_339_, v_values_340_, v_recArgInfos_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec_ref(v_fnNames_338_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0_spec__1(lean_object* v_xs_348_, lean_object* v_v_349_, lean_object* v_i_350_){
_start:
{
lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_351_ = lean_array_get_size(v_xs_348_);
v___x_352_ = lean_nat_dec_lt(v_i_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; 
lean_dec(v_i_350_);
v___x_353_ = lean_box(0);
return v___x_353_;
}
else
{
lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_354_ = lean_array_fget_borrowed(v_xs_348_, v_i_350_);
v___x_355_ = lean_expr_eqv(v___x_354_, v_v_349_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_357_ = lean_nat_add(v_i_350_, v___x_356_);
lean_dec(v_i_350_);
v_i_350_ = v___x_357_;
goto _start;
}
else
{
lean_object* v___x_359_; 
v___x_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_359_, 0, v_i_350_);
return v___x_359_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_360_, lean_object* v_v_361_, lean_object* v_i_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0_spec__1(v_xs_360_, v_v_361_, v_i_362_);
lean_dec_ref(v_v_361_);
lean_dec_ref(v_xs_360_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0(lean_object* v_xs_364_, lean_object* v_v_365_){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = lean_unsigned_to_nat(0u);
v___x_367_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0_spec__1(v_xs_364_, v_v_365_, v___x_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0___boxed(lean_object* v_xs_368_, lean_object* v_v_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0(v_xs_368_, v_v_369_);
lean_dec_ref(v_v_369_);
lean_dec_ref(v_xs_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0(lean_object* v_xs_371_, lean_object* v_v_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0_spec__0(v_xs_371_, v_v_372_);
if (!lean_is_scalar(v___x_373_))
{
lean_object* v_val_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_382_; 
v_val_375_ = lean_ctor_get(v___x_373_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_373_);
if (v_isSharedCheck_382_ == 0)
{
v___x_377_ = v___x_373_;
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_val_375_);
lean_dec(v___x_373_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_380_; 
if (v_isShared_378_ == 0)
{
v___x_380_ = v___x_377_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_val_375_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
else
{
lean_object* v___x_374_; 
v___x_374_ = lean_box(0);
return v___x_374_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0___boxed(lean_object* v_xs_383_, lean_object* v_v_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0(v_xs_383_, v_v_384_);
lean_dec_ref(v_v_384_);
lean_dec_ref(v_xs_383_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__1(lean_object* v_xs_386_, lean_object* v_as_387_, size_t v_sz_388_, size_t v_i_389_, lean_object* v_b_390_){
_start:
{
lean_object* v_a_392_; uint8_t v___x_396_; 
v___x_396_ = lean_usize_dec_lt(v_i_389_, v_sz_388_);
if (v___x_396_ == 0)
{
return v_b_390_;
}
else
{
lean_object* v_a_397_; lean_object* v___x_398_; 
v_a_397_ = lean_array_uget_borrowed(v_as_387_, v_i_389_);
v___x_398_ = l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0(v_xs_386_, v_a_397_);
if (lean_obj_tag(v___x_398_) == 1)
{
lean_object* v_val_399_; uint8_t v___x_400_; 
v_val_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_val_399_);
lean_dec_ref_known(v___x_398_, 1);
v___x_400_ = lean_nat_dec_lt(v_val_399_, v_b_390_);
if (v___x_400_ == 0)
{
lean_dec(v_val_399_);
v_a_392_ = v_b_390_;
goto v___jp_391_;
}
else
{
lean_dec(v_b_390_);
v_a_392_ = v_val_399_;
goto v___jp_391_;
}
}
else
{
lean_dec(v___x_398_);
v_a_392_ = v_b_390_;
goto v___jp_391_;
}
}
v___jp_391_:
{
size_t v___x_393_; size_t v___x_394_; 
v___x_393_ = ((size_t)1ULL);
v___x_394_ = lean_usize_add(v_i_389_, v___x_393_);
v_i_389_ = v___x_394_;
v_b_390_ = v_a_392_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__1___boxed(lean_object* v_xs_401_, lean_object* v_as_402_, lean_object* v_sz_403_, lean_object* v_i_404_, lean_object* v_b_405_){
_start:
{
size_t v_sz_boxed_406_; size_t v_i_boxed_407_; lean_object* v_res_408_; 
v_sz_boxed_406_ = lean_unbox_usize(v_sz_403_);
lean_dec(v_sz_403_);
v_i_boxed_407_ = lean_unbox_usize(v_i_404_);
lean_dec(v_i_404_);
v_res_408_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__1(v_xs_401_, v_as_402_, v_sz_boxed_406_, v_i_boxed_407_, v_b_405_);
lean_dec_ref(v_as_402_);
lean_dec_ref(v_xs_401_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos(lean_object* v_xs_409_, lean_object* v_indices_410_){
_start:
{
lean_object* v_minPos_411_; size_t v_sz_412_; size_t v___x_413_; lean_object* v___x_414_; 
v_minPos_411_ = lean_array_get_size(v_xs_409_);
v_sz_412_ = lean_array_size(v_indices_410_);
v___x_413_ = ((size_t)0ULL);
v___x_414_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__1(v_xs_409_, v_indices_410_, v_sz_412_, v___x_413_, v_minPos_411_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos___boxed(lean_object* v_xs_415_, lean_object* v_indices_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos(v_xs_415_, v_indices_416_);
lean_dec_ref(v_indices_416_);
lean_dec_ref(v_xs_415_);
return v_res_417_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__0(lean_object* v_x_418_){
_start:
{
uint8_t v___x_419_; 
v___x_419_ = 0;
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__0___boxed(lean_object* v_x_420_){
_start:
{
uint8_t v_res_421_; lean_object* v_r_422_; 
v_res_421_ = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__0(v_x_420_);
lean_dec(v_x_420_);
v_r_422_ = lean_box(v_res_421_);
return v_r_422_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__1(lean_object* v_fvarId_423_, lean_object* v_x_424_){
_start:
{
uint8_t v___x_425_; 
v___x_425_ = l_Lean_instBEqFVarId_beq(v_fvarId_423_, v_x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__1___boxed(lean_object* v_fvarId_426_, lean_object* v_x_427_){
_start:
{
uint8_t v_res_428_; lean_object* v_r_429_; 
v_res_428_ = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__1(v_fvarId_426_, v_x_427_);
lean_dec(v_x_427_);
lean_dec(v_fvarId_426_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_box(0);
v___x_432_ = lean_unsigned_to_nat(16u);
v___x_433_ = lean_mk_array(v___x_432_, v___x_431_);
return v___x_433_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_434_ = lean_obj_once(&l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__1, &l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__1_once, _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__1);
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___x_434_);
return v___x_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg(lean_object* v_e_437_, lean_object* v_fvarId_438_, lean_object* v___y_439_){
_start:
{
lean_object* v___f_441_; lean_object* v___f_442_; lean_object* v___x_443_; uint8_t v_fst_445_; lean_object* v_mctx_446_; lean_object* v___y_464_; lean_object* v_mctx_469_; lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v___f_441_ = ((lean_object*)(l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__0));
v___f_442_ = lean_alloc_closure((void*)(l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_442_, 0, v_fvarId_438_);
v___x_443_ = lean_st_ref_get(v___y_439_);
v_mctx_469_ = lean_ctor_get(v___x_443_, 0);
lean_inc_ref_n(v_mctx_469_, 2);
lean_dec(v___x_443_);
v___x_470_ = lean_obj_once(&l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__2, &l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___closed__2);
v___x_471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v_mctx_469_);
v___x_472_ = l_Lean_Expr_hasFVar(v_e_437_);
if (v___x_472_ == 0)
{
uint8_t v___x_473_; 
v___x_473_ = l_Lean_Expr_hasMVar(v_e_437_);
if (v___x_473_ == 0)
{
lean_dec_ref_known(v___x_471_, 2);
lean_dec_ref(v___f_442_);
lean_dec_ref(v_e_437_);
v_fst_445_ = v___x_473_;
v_mctx_446_ = v_mctx_469_;
goto v___jp_444_;
}
else
{
lean_object* v___x_474_; 
lean_dec_ref(v_mctx_469_);
v___x_474_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_442_, v___f_441_, v_e_437_, v___x_471_);
v___y_464_ = v___x_474_;
goto v___jp_463_;
}
}
else
{
lean_object* v___x_475_; 
lean_dec_ref(v_mctx_469_);
v___x_475_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_442_, v___f_441_, v_e_437_, v___x_471_);
v___y_464_ = v___x_475_;
goto v___jp_463_;
}
v___jp_444_:
{
lean_object* v___x_447_; lean_object* v_cache_448_; lean_object* v_zetaDeltaFVarIds_449_; lean_object* v_postponed_450_; lean_object* v_diag_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_461_; 
v___x_447_ = lean_st_ref_take(v___y_439_);
v_cache_448_ = lean_ctor_get(v___x_447_, 1);
v_zetaDeltaFVarIds_449_ = lean_ctor_get(v___x_447_, 2);
v_postponed_450_ = lean_ctor_get(v___x_447_, 3);
v_diag_451_ = lean_ctor_get(v___x_447_, 4);
v_isSharedCheck_461_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_461_ == 0)
{
lean_object* v_unused_462_; 
v_unused_462_ = lean_ctor_get(v___x_447_, 0);
lean_dec(v_unused_462_);
v___x_453_ = v___x_447_;
v_isShared_454_ = v_isSharedCheck_461_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_diag_451_);
lean_inc(v_postponed_450_);
lean_inc(v_zetaDeltaFVarIds_449_);
lean_inc(v_cache_448_);
lean_dec(v___x_447_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_461_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_456_; 
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 0, v_mctx_446_);
v___x_456_ = v___x_453_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_mctx_446_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v_cache_448_);
lean_ctor_set(v_reuseFailAlloc_460_, 2, v_zetaDeltaFVarIds_449_);
lean_ctor_set(v_reuseFailAlloc_460_, 3, v_postponed_450_);
lean_ctor_set(v_reuseFailAlloc_460_, 4, v_diag_451_);
v___x_456_ = v_reuseFailAlloc_460_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
lean_object* v___x_457_; uint8_t v_tag_458_; lean_object* v___x_459_; 
v___x_457_ = lean_st_ref_put(v___y_439_, v___x_456_);
v_tag_458_ = 0;
v___x_459_ = lean_box(v_fst_445_);
struct lean_results_1 _res = {v___x_459_, v_tag_458_};
return _res;
}
}
}
v___jp_463_:
{
lean_object* v_snd_465_; lean_object* v_fst_466_; lean_object* v_mctx_467_; uint8_t v___x_468_; 
v_snd_465_ = lean_ctor_get(v___y_464_, 1);
lean_inc(v_snd_465_);
v_fst_466_ = lean_ctor_get(v___y_464_, 0);
lean_inc(v_fst_466_);
lean_dec_ref(v___y_464_);
v_mctx_467_ = lean_ctor_get(v_snd_465_, 1);
lean_inc_ref(v_mctx_467_);
lean_dec(v_snd_465_);
v___x_468_ = lean_unbox(v_fst_466_);
lean_dec(v_fst_466_);
v_fst_445_ = v___x_468_;
v_mctx_446_ = v_mctx_467_;
goto v___jp_444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg___boxed(lean_object* v_e_476_, lean_object* v_fvarId_477_, lean_object* v___y_478_, lean_object* v___y_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg(v_e_476_, v_fvarId_477_, v___y_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v___y_478_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0(lean_object* v_e_481_, lean_object* v_fvarId_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
return l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg(v_e_481_, v_fvarId_482_, v___y_484_);
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___boxed(lean_object* v_e_490_, lean_object* v_fvarId_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
lean_object* v_res_497_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0(v_e_490_, v_fvarId_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v_res_497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_497_, 0, _res.v0);
}
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
return v_res_497_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1_spec__1(lean_object* v_a_498_, lean_object* v_as_499_, size_t v_i_500_, size_t v_stop_501_){
_start:
{
uint8_t v___x_502_; 
v___x_502_ = lean_usize_dec_eq(v_i_500_, v_stop_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = lean_array_uget_borrowed(v_as_499_, v_i_500_);
v___x_504_ = lean_expr_eqv(v_a_498_, v___x_503_);
if (v___x_504_ == 0)
{
size_t v___x_505_; size_t v___x_506_; 
v___x_505_ = ((size_t)1ULL);
v___x_506_ = lean_usize_add(v_i_500_, v___x_505_);
v_i_500_ = v___x_506_;
goto _start;
}
else
{
return v___x_504_;
}
}
else
{
uint8_t v___x_508_; 
v___x_508_ = 0;
return v___x_508_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1_spec__1___boxed(lean_object* v_a_509_, lean_object* v_as_510_, lean_object* v_i_511_, lean_object* v_stop_512_){
_start:
{
size_t v_i_boxed_513_; size_t v_stop_boxed_514_; uint8_t v_res_515_; lean_object* v_r_516_; 
v_i_boxed_513_ = lean_unbox_usize(v_i_511_);
lean_dec(v_i_511_);
v_stop_boxed_514_ = lean_unbox_usize(v_stop_512_);
lean_dec(v_stop_512_);
v_res_515_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1_spec__1(v_a_509_, v_as_510_, v_i_boxed_513_, v_stop_boxed_514_);
lean_dec_ref(v_as_510_);
lean_dec_ref(v_a_509_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1(lean_object* v_as_517_, lean_object* v_a_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_519_ = lean_unsigned_to_nat(0u);
v___x_520_ = lean_array_get_size(v_as_517_);
v___x_521_ = lean_nat_dec_lt(v___x_519_, v___x_520_);
if (v___x_521_ == 0)
{
return v___x_521_;
}
else
{
size_t v___x_522_; size_t v___x_523_; uint8_t v___x_524_; 
v___x_522_ = ((size_t)0ULL);
v___x_523_ = lean_usize_of_nat(v___x_520_);
v___x_524_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1_spec__1(v_a_518_, v_as_517_, v___x_522_, v___x_523_);
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1___boxed(lean_object* v_as_525_, lean_object* v_a_526_){
_start:
{
uint8_t v_res_527_; lean_object* v_r_528_; 
v_res_527_ = l_Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1(v_as_525_, v_a_526_);
lean_dec_ref(v_a_526_);
lean_dec_ref(v_as_525_);
v_r_528_ = lean_box(v_res_527_);
return v_r_528_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2(lean_object* v_a_532_, lean_object* v_indices_533_, lean_object* v_a_534_, lean_object* v_as_535_, size_t v_sz_536_, size_t v_i_537_, lean_object* v_b_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_a_545_; uint8_t v___x_550_; 
v___x_550_ = lean_usize_dec_lt(v_i_537_, v_sz_536_);
if (v___x_550_ == 0)
{
uint8_t v_tag_551_; 
lean_dec_ref(v_a_534_);
lean_dec_ref(v_a_532_);
v_tag_551_ = 0;
struct lean_results_1 _res = {v_b_538_, v_tag_551_};
return _res;
}
else
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v_a_554_; lean_object* v___x_555_; lean_object* v___y_556_; uint8_t v___y_557_; 
lean_dec_ref(v_b_538_);
v___x_552_ = lean_box(0);
v___x_553_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_a_554_ = lean_array_uget_borrowed(v_as_535_, v_i_537_);
v___x_555_ = l_Lean_Expr_fvarId_x21(v_a_554_);
lean_inc_ref(v_a_532_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg(v_a_532_, v___x_555_, v___y_540_);
v___y_556_ = _res.v0;
v___y_557_ = _res.v1;
}
if (v___y_557_ == 0)
{
uint8_t v___x_558_; 
v___x_558_ = l_Array_contains___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__1(v_indices_533_, v_a_554_);
if (v___x_558_ == 0)
{
uint8_t v___x_559_; 
v___x_559_ = lean_unbox(v___y_556_);
lean_dec(v___y_556_);
if (v___x_559_ == 0)
{
v_a_545_ = v___x_553_;
goto v___jp_544_;
}
else
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v_tag_564_; 
lean_dec_ref(v_a_532_);
lean_inc(v_a_554_);
v___x_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_560_, 0, v_a_534_);
lean_ctor_set(v___x_560_, 1, v_a_554_);
v___x_561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_561_, 0, v___x_560_);
v___x_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
v___x_563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
lean_ctor_set(v___x_563_, 1, v___x_552_);
v_tag_564_ = 0;
struct lean_results_1 _res = {v___x_563_, v_tag_564_};
return _res;
}
}
else
{
lean_dec(v___y_556_);
v_a_545_ = v___x_553_;
goto v___jp_544_;
}
}
else
{
uint8_t v_tag_565_; 
lean_dec_ref(v_a_534_);
lean_dec_ref(v_a_532_);
v_tag_565_ = 1;
struct lean_results_1 _res = {v___y_556_, v_tag_565_};
return _res;
}
}
v___jp_544_:
{
size_t v___x_546_; size_t v___x_547_; 
v___x_546_ = ((size_t)1ULL);
v___x_547_ = lean_usize_add(v_i_537_, v___x_546_);
lean_inc_ref(v_a_545_);
v_i_537_ = v___x_547_;
v_b_538_ = v_a_545_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___boxed(lean_object* v_a_566_, lean_object* v_indices_567_, lean_object* v_a_568_, lean_object* v_as_569_, lean_object* v_sz_570_, lean_object* v_i_571_, lean_object* v_b_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
size_t v_sz_boxed_578_; size_t v_i_boxed_579_; lean_object* v_res_580_; 
v_sz_boxed_578_ = lean_unbox_usize(v_sz_570_);
lean_dec(v_sz_570_);
v_i_boxed_579_ = lean_unbox_usize(v_i_571_);
lean_dec(v_i_571_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2(v_a_566_, v_indices_567_, v_a_568_, v_as_569_, v_sz_boxed_578_, v_i_boxed_579_, v_b_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec_ref(v_as_569_);
lean_dec_ref(v_indices_567_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3_spec__4(lean_object* v_ys_581_, lean_object* v_indices_582_, lean_object* v_as_583_, size_t v_sz_584_, size_t v_i_585_, lean_object* v_b_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
uint8_t v___x_592_; 
v___x_592_ = lean_usize_dec_lt(v_i_585_, v_sz_584_);
if (v___x_592_ == 0)
{
uint8_t v_tag_593_; 
v_tag_593_ = 0;
struct lean_results_1 _res = {v_b_586_, v_tag_593_};
return _res;
}
else
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v_a_596_; lean_object* v___x_597_; 
lean_dec_ref(v_b_586_);
v___x_594_ = lean_box(0);
v___x_595_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_a_596_ = lean_array_uget_borrowed(v_as_583_, v_i_585_);
lean_inc(v_a_596_);
v___x_597_ = lean_infer_type(v_a_596_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
if (lean_ptr_tag(v___x_597_) == 0)
{
lean_object* v_a_598_; size_t v_sz_599_; size_t v___x_600_; lean_object* v___y_601_; uint8_t v___y_602_; 
v_a_598_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_a_598_);
lean_dec_ref_known(v___x_597_, 1);
v_sz_599_ = lean_array_size(v_ys_581_);
v___x_600_ = ((size_t)0ULL);
lean_inc(v_a_596_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2(v_a_598_, v_indices_582_, v_a_596_, v_ys_581_, v_sz_599_, v___x_600_, v___x_595_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
lean_object* v_fst_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_615_; 
v_fst_603_ = lean_ctor_get(v___y_601_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v___y_601_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; 
v_unused_616_ = lean_ctor_get(v___y_601_, 1);
lean_dec(v_unused_616_);
v___x_605_ = v___y_601_;
v_isShared_606_ = v_isSharedCheck_615_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_fst_603_);
lean_dec(v___y_601_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_615_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
if (!lean_is_scalar(v_fst_603_))
{
lean_object* v___x_612_; 
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 1, v___x_594_);
v___x_612_ = v___x_605_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_fst_603_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v___x_594_);
v___x_612_ = v_reuseFailAlloc_614_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
uint8_t v_tag_613_; 
v_tag_613_ = 0;
struct lean_results_1 _res = {v___x_612_, v_tag_613_};
return _res;
}
}
else
{
size_t v___x_607_; size_t v___x_608_; 
lean_del_object(v___x_605_);
v___x_607_ = ((size_t)1ULL);
v___x_608_ = lean_usize_add(v_i_585_, v___x_607_);
v_i_585_ = v___x_608_;
v_b_586_ = v___x_595_;
goto _start;
}
}
}
else
{
struct lean_results_1 _res = {v___y_601_, v___y_602_};
return _res;
}
}
else
{
lean_object* v_a_617_; uint8_t v_tag_618_; 
v_a_617_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_a_617_);
lean_dec_ref_known(v___x_597_, 1);
v_tag_618_ = 1;
struct lean_results_1 _res = {v_a_617_, v_tag_618_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3_spec__4___boxed(lean_object* v_ys_619_, lean_object* v_indices_620_, lean_object* v_as_621_, lean_object* v_sz_622_, lean_object* v_i_623_, lean_object* v_b_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_){
_start:
{
size_t v_sz_boxed_630_; size_t v_i_boxed_631_; lean_object* v_res_632_; 
v_sz_boxed_630_ = lean_unbox_usize(v_sz_622_);
lean_dec(v_sz_622_);
v_i_boxed_631_ = lean_unbox_usize(v_i_623_);
lean_dec(v_i_623_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3_spec__4(v_ys_619_, v_indices_620_, v_as_621_, v_sz_boxed_630_, v_i_boxed_631_, v_b_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
lean_dec_ref(v_as_621_);
lean_dec_ref(v_indices_620_);
lean_dec_ref(v_ys_619_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3(lean_object* v_indices_633_, lean_object* v_ys_634_, lean_object* v_as_635_, size_t v_sz_636_, size_t v_i_637_, lean_object* v_b_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
uint8_t v___x_644_; 
v___x_644_ = lean_usize_dec_lt(v_i_637_, v_sz_636_);
if (v___x_644_ == 0)
{
uint8_t v_tag_645_; 
v_tag_645_ = 0;
struct lean_results_1 _res = {v_b_638_, v_tag_645_};
return _res;
}
else
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v_a_648_; lean_object* v___x_649_; 
lean_dec_ref(v_b_638_);
v___x_646_ = lean_box(0);
v___x_647_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_a_648_ = lean_array_uget_borrowed(v_as_635_, v_i_637_);
lean_inc(v_a_648_);
v___x_649_ = lean_infer_type(v_a_648_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
if (lean_ptr_tag(v___x_649_) == 0)
{
lean_object* v_a_650_; size_t v_sz_651_; size_t v___x_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
v_a_650_ = lean_ctor_get(v___x_649_, 0);
lean_inc(v_a_650_);
lean_dec_ref_known(v___x_649_, 1);
v_sz_651_ = lean_array_size(v_ys_634_);
v___x_652_ = ((size_t)0ULL);
lean_inc(v_a_648_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2(v_a_650_, v_indices_633_, v_a_648_, v_ys_634_, v_sz_651_, v___x_652_, v___x_647_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_object* v_fst_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_667_; 
v_fst_655_ = lean_ctor_get(v___y_653_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___y_653_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; 
v_unused_668_ = lean_ctor_get(v___y_653_, 1);
lean_dec(v_unused_668_);
v___x_657_ = v___y_653_;
v_isShared_658_ = v_isSharedCheck_667_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_fst_655_);
lean_dec(v___y_653_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_667_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
if (!lean_is_scalar(v_fst_655_))
{
lean_object* v___x_664_; 
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v___x_646_);
v___x_664_ = v___x_657_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_fst_655_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v___x_646_);
v___x_664_ = v_reuseFailAlloc_666_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
uint8_t v_tag_665_; 
v_tag_665_ = 0;
struct lean_results_1 _res = {v___x_664_, v_tag_665_};
return _res;
}
}
else
{
size_t v___x_659_; size_t v___x_660_; 
lean_del_object(v___x_657_);
v___x_659_ = ((size_t)1ULL);
v___x_660_ = lean_usize_add(v_i_637_, v___x_659_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3_spec__4(v_ys_634_, v_indices_633_, v_as_635_, v_sz_636_, v___x_660_, v___x_647_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
}
}
}
else
{
struct lean_results_1 _res = {v___y_653_, v___y_654_};
return _res;
}
}
else
{
lean_object* v_a_669_; uint8_t v_tag_670_; 
v_a_669_ = lean_ctor_get(v___x_649_, 0);
lean_inc(v_a_669_);
lean_dec_ref_known(v___x_649_, 1);
v_tag_670_ = 1;
struct lean_results_1 _res = {v_a_669_, v_tag_670_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3___boxed(lean_object* v_indices_671_, lean_object* v_ys_672_, lean_object* v_as_673_, lean_object* v_sz_674_, lean_object* v_i_675_, lean_object* v_b_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
size_t v_sz_boxed_682_; size_t v_i_boxed_683_; lean_object* v_res_684_; 
v_sz_boxed_682_ = lean_unbox_usize(v_sz_674_);
lean_dec(v_sz_674_);
v_i_boxed_683_ = lean_unbox_usize(v_i_675_);
lean_dec(v_i_675_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3(v_indices_671_, v_ys_672_, v_as_673_, v_sz_boxed_682_, v_i_boxed_683_, v_b_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v___y_680_);
lean_dec_ref(v___y_679_);
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec_ref(v_as_673_);
lean_dec_ref(v_ys_672_);
lean_dec_ref(v_indices_671_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f(lean_object* v_ys_685_, lean_object* v_indices_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; size_t v_sz_694_; size_t v___x_695_; lean_object* v___y_696_; uint8_t v___y_697_; 
v___x_692_ = lean_box(0);
v___x_693_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_sz_694_ = lean_array_size(v_indices_686_);
v___x_695_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__3(v_indices_686_, v_ys_685_, v_indices_686_, v_sz_694_, v___x_695_, v___x_693_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v_fst_698_; 
v_fst_698_ = lean_ctor_get(v___y_696_, 0);
lean_inc(v_fst_698_);
lean_dec(v___y_696_);
if (!lean_is_scalar(v_fst_698_))
{
lean_object* v_val_700_; uint8_t v_tag_701_; 
v_val_700_ = lean_ctor_get(v_fst_698_, 0);
lean_inc(v_val_700_);
lean_dec_ref_known(v_fst_698_, 1);
v_tag_701_ = 0;
struct lean_results_1 _res = {v_val_700_, v_tag_701_};
return _res;
}
else
{
uint8_t v_tag_699_; 
v_tag_699_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_699_};
return _res;
}
}
else
{
uint8_t v_tag_702_; 
v_tag_702_ = 1;
struct lean_results_1 _res = {v___y_696_, v_tag_702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f___boxed(lean_object* v_ys_703_, lean_object* v_indices_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_res_710_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f(v_ys_703_, v_indices_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_);
v_res_710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_710_, 0, _res.v0);
}
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
lean_dec(v_a_706_);
lean_dec_ref(v_a_705_);
lean_dec_ref(v_indices_704_);
lean_dec_ref(v_ys_703_);
return v_res_710_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg(lean_object* v_a_711_, lean_object* v_as_712_, size_t v_sz_713_, size_t v_i_714_, lean_object* v_b_715_, lean_object* v___y_716_){
_start:
{
uint8_t v___x_718_; 
v___x_718_ = lean_usize_dec_lt(v_i_714_, v_sz_713_);
if (v___x_718_ == 0)
{
uint8_t v_tag_719_; 
lean_dec_ref(v_a_711_);
v_tag_719_ = 0;
struct lean_results_1 _res = {v_b_715_, v_tag_719_};
return _res;
}
else
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v_a_722_; lean_object* v___x_723_; lean_object* v___y_724_; uint8_t v___y_725_; 
lean_dec_ref(v_b_715_);
v___x_720_ = lean_box(0);
v___x_721_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_a_722_ = lean_array_uget_borrowed(v_as_712_, v_i_714_);
v___x_723_ = l_Lean_Expr_fvarId_x21(v_a_722_);
lean_inc_ref(v_a_711_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__0___redArg(v_a_711_, v___x_723_, v___y_716_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
if (v___y_725_ == 0)
{
uint8_t v___x_726_; 
v___x_726_ = lean_unbox(v___y_724_);
lean_dec(v___y_724_);
if (v___x_726_ == 0)
{
size_t v___x_727_; size_t v___x_728_; 
v___x_727_ = ((size_t)1ULL);
v___x_728_ = lean_usize_add(v_i_714_, v___x_727_);
v_i_714_ = v___x_728_;
v_b_715_ = v___x_721_;
goto _start;
}
else
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v_tag_735_; 
lean_inc(v_a_722_);
v___x_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_731_, 0, v_a_711_);
lean_ctor_set(v___x_731_, 1, v_a_722_);
v___x_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
v___x_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v___x_720_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
else
{
uint8_t v_tag_736_; 
lean_dec_ref(v_a_711_);
v_tag_736_ = 1;
struct lean_results_1 _res = {v___y_724_, v_tag_736_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg___boxed(lean_object* v_a_737_, lean_object* v_as_738_, lean_object* v_sz_739_, lean_object* v_i_740_, lean_object* v_b_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
size_t v_sz_boxed_744_; size_t v_i_boxed_745_; lean_object* v_res_746_; 
v_sz_boxed_744_ = lean_unbox_usize(v_sz_739_);
lean_dec(v_sz_739_);
v_i_boxed_745_ = lean_unbox_usize(v_i_740_);
lean_dec(v_i_740_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg(v_a_737_, v_as_738_, v_sz_boxed_744_, v_i_boxed_745_, v_b_741_, v___y_742_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v___y_742_);
lean_dec_ref(v_as_738_);
return v_res_746_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__1(lean_object* v_ys_747_, lean_object* v_as_748_, size_t v_sz_749_, size_t v_i_750_, lean_object* v_b_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = lean_usize_dec_lt(v_i_750_, v_sz_749_);
if (v___x_757_ == 0)
{
uint8_t v_tag_758_; 
v_tag_758_ = 0;
struct lean_results_1 _res = {v_b_751_, v_tag_758_};
return _res;
}
else
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v_a_761_; size_t v_sz_762_; size_t v___x_763_; lean_object* v___y_764_; uint8_t v___y_765_; 
lean_dec_ref(v_b_751_);
v___x_759_ = lean_box(0);
v___x_760_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_a_761_ = lean_array_uget_borrowed(v_as_748_, v_i_750_);
v_sz_762_ = lean_array_size(v_ys_747_);
v___x_763_ = ((size_t)0ULL);
lean_inc(v_a_761_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg(v_a_761_, v_ys_747_, v_sz_762_, v___x_763_, v___x_760_, v___y_753_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
if (v___y_765_ == 0)
{
lean_object* v_fst_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_778_; 
v_fst_766_ = lean_ctor_get(v___y_764_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v___y_764_);
if (v_isSharedCheck_778_ == 0)
{
lean_object* v_unused_779_; 
v_unused_779_ = lean_ctor_get(v___y_764_, 1);
lean_dec(v_unused_779_);
v___x_768_ = v___y_764_;
v_isShared_769_ = v_isSharedCheck_778_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_fst_766_);
lean_dec(v___y_764_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_778_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
if (!lean_is_scalar(v_fst_766_))
{
lean_object* v___x_775_; 
if (v_isShared_769_ == 0)
{
lean_ctor_set(v___x_768_, 1, v___x_759_);
v___x_775_ = v___x_768_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_fst_766_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v___x_759_);
v___x_775_ = v_reuseFailAlloc_777_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
uint8_t v_tag_776_; 
v_tag_776_ = 0;
struct lean_results_1 _res = {v___x_775_, v_tag_776_};
return _res;
}
}
else
{
size_t v___x_770_; size_t v___x_771_; 
lean_del_object(v___x_768_);
v___x_770_ = ((size_t)1ULL);
v___x_771_ = lean_usize_add(v_i_750_, v___x_770_);
v_i_750_ = v___x_771_;
v_b_751_ = v___x_760_;
goto _start;
}
}
}
else
{
struct lean_results_1 _res = {v___y_764_, v___y_765_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__1___boxed(lean_object* v_ys_780_, lean_object* v_as_781_, lean_object* v_sz_782_, lean_object* v_i_783_, lean_object* v_b_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
size_t v_sz_boxed_790_; size_t v_i_boxed_791_; lean_object* v_res_792_; 
v_sz_boxed_790_ = lean_unbox_usize(v_sz_782_);
lean_dec(v_sz_782_);
v_i_boxed_791_ = lean_unbox_usize(v_i_783_);
lean_dec(v_i_783_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__1(v_ys_780_, v_as_781_, v_sz_boxed_790_, v_i_boxed_791_, v_b_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec_ref(v_as_781_);
lean_dec_ref(v_ys_780_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f(lean_object* v_ys_793_, lean_object* v_indParams_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
lean_object* v___x_800_; lean_object* v___x_801_; size_t v_sz_802_; size_t v___x_803_; lean_object* v___y_804_; uint8_t v___y_805_; 
v___x_800_ = lean_box(0);
v___x_801_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f_spec__2___closed__0));
v_sz_802_ = lean_array_size(v_indParams_794_);
v___x_803_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__1(v_ys_793_, v_indParams_794_, v_sz_802_, v___x_803_, v___x_801_, v_a_795_, v_a_796_, v_a_797_, v_a_798_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v_fst_806_; 
v_fst_806_ = lean_ctor_get(v___y_804_, 0);
lean_inc(v_fst_806_);
lean_dec(v___y_804_);
if (!lean_is_scalar(v_fst_806_))
{
lean_object* v_val_808_; uint8_t v_tag_809_; 
v_val_808_ = lean_ctor_get(v_fst_806_, 0);
lean_inc(v_val_808_);
lean_dec_ref_known(v_fst_806_, 1);
v_tag_809_ = 0;
struct lean_results_1 _res = {v_val_808_, v_tag_809_};
return _res;
}
else
{
uint8_t v_tag_807_; 
v_tag_807_ = 0;
struct lean_results_1 _res = {v___x_800_, v_tag_807_};
return _res;
}
}
else
{
uint8_t v_tag_810_; 
v_tag_810_ = 1;
struct lean_results_1 _res = {v___y_804_, v_tag_810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f___boxed(lean_object* v_ys_811_, lean_object* v_indParams_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_){
_start:
{
lean_object* v_res_818_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f(v_ys_811_, v_indParams_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
v_res_818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_818_, 0, _res.v0);
}
lean_dec(v_a_816_);
lean_dec_ref(v_a_815_);
lean_dec(v_a_814_);
lean_dec_ref(v_a_813_);
lean_dec_ref(v_indParams_812_);
lean_dec_ref(v_ys_811_);
return v_res_818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0(lean_object* v_a_819_, lean_object* v_as_820_, size_t v_sz_821_, size_t v_i_822_, lean_object* v_b_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___redArg(v_a_819_, v_as_820_, v_sz_821_, v_i_822_, v_b_823_, v___y_825_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0___boxed(lean_object* v_a_831_, lean_object* v_as_832_, lean_object* v_sz_833_, lean_object* v_i_834_, lean_object* v_b_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_){
_start:
{
size_t v_sz_boxed_841_; size_t v_i_boxed_842_; lean_object* v_res_843_; 
v_sz_boxed_841_ = lean_unbox_usize(v_sz_833_);
lean_dec(v_sz_833_);
v_i_boxed_842_ = lean_unbox_usize(v_i_834_);
lean_dec(v_i_834_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f_spec__0(v_a_831_, v_as_832_, v_sz_boxed_841_, v_i_boxed_842_, v_b_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_);
v_res_843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_843_, 0, _res.v0);
}
lean_dec(v___y_839_);
lean_dec_ref(v___y_838_);
lean_dec(v___y_837_);
lean_dec_ref(v___y_836_);
lean_dec_ref(v_as_832_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__1(lean_object* v_msg_844_){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = lean_unsigned_to_nat(0u);
v___x_846_ = lean_panic_fn_borrowed(v___x_845_, v_msg_844_);
return v___x_846_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2(lean_object* v_msg_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v___f_854_; lean_object* v___x_4394__overap_855_; lean_object* v___x_856_; 
v___f_854_ = ((lean_object*)(l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2___closed__0));
v___x_4394__overap_855_ = lean_panic_fn_borrowed(v___f_854_, v_msg_848_);
lean_inc(v___y_852_);
lean_inc_ref(v___y_851_);
lean_inc(v___y_850_);
lean_inc_ref(v___y_849_);
v___x_856_ = lean_apply_5(v___x_4394__overap_855_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_856_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_856_);
lean_dec_ref(v___x_856_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2___boxed(lean_object* v_msg_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2(v_msg_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
return v_res_863_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__3(void){
_start:
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_867_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__2));
v___x_868_ = lean_unsigned_to_nat(107u);
v___x_869_ = lean_unsigned_to_nat(97u);
v___x_870_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__1));
v___x_871_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0));
v___x_872_ = l_mkPanicMessageWithDecl(v___x_871_, v___x_870_, v___x_869_, v___x_868_, v___x_867_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5(lean_object* v_xs_873_, size_t v_sz_874_, size_t v_i_875_, lean_object* v_bs_876_){
_start:
{
uint8_t v___x_877_; 
v___x_877_ = lean_usize_dec_lt(v_i_875_, v_sz_874_);
if (v___x_877_ == 0)
{
return v_bs_876_;
}
else
{
lean_object* v_v_878_; lean_object* v___x_879_; lean_object* v_bs_x27_880_; lean_object* v___y_882_; lean_object* v___x_887_; 
v_v_878_ = lean_array_uget(v_bs_876_, v_i_875_);
v___x_879_ = lean_unsigned_to_nat(0u);
v_bs_x27_880_ = lean_array_uset(v_bs_876_, v_i_875_, v___x_879_);
v___x_887_ = l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0(v_xs_873_, v_v_878_);
lean_dec(v_v_878_);
if (!lean_is_scalar(v___x_887_))
{
lean_object* v_val_890_; 
v_val_890_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_val_890_);
lean_dec_ref_known(v___x_887_, 1);
v___y_882_ = v_val_890_;
goto v___jp_881_;
}
else
{
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__3);
v___x_889_ = l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__1(v___x_888_);
v___y_882_ = v___x_889_;
goto v___jp_881_;
}
v___jp_881_:
{
size_t v___x_883_; size_t v___x_884_; lean_object* v___x_885_; 
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_add(v_i_875_, v___x_883_);
v___x_885_ = lean_array_uset(v_bs_x27_880_, v_i_875_, v___y_882_);
v_i_875_ = v___x_884_;
v_bs_876_ = v___x_885_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___boxed(lean_object* v_xs_891_, lean_object* v_sz_892_, lean_object* v_i_893_, lean_object* v_bs_894_){
_start:
{
size_t v_sz_boxed_895_; size_t v_i_boxed_896_; lean_object* v_res_897_; 
v_sz_boxed_895_ = lean_unbox_usize(v_sz_892_);
lean_dec(v_sz_892_);
v_i_boxed_896_ = lean_unbox_usize(v_i_893_);
lean_dec(v_i_893_);
v_res_897_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5(v_xs_891_, v_sz_boxed_895_, v_i_boxed_896_, v_bs_894_);
lean_dec_ref(v_xs_891_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(lean_object* v_msg_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
lean_object* v_ref_904_; lean_object* v___y_905_; uint8_t v___y_906_; lean_object* v___x_907_; uint8_t v_tag_908_; 
v_ref_904_ = lean_ctor_get(v___y_901_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(v_msg_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
lean_inc(v_ref_904_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v_ref_904_);
lean_ctor_set(v___x_907_, 1, v___y_905_);
v_tag_908_ = 1;
struct lean_results_1 _res = {v___x_907_, v_tag_908_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg___boxed(lean_object* v_msg_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v_msg_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5_spec__7(lean_object* v_xs_916_, lean_object* v_v_917_, lean_object* v_i_918_){
_start:
{
lean_object* v___x_919_; uint8_t v___x_920_; 
v___x_919_ = lean_array_get_size(v_xs_916_);
v___x_920_ = lean_nat_dec_lt(v_i_918_, v___x_919_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; 
lean_dec(v_i_918_);
v___x_921_ = lean_box(0);
return v___x_921_;
}
else
{
lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_922_ = lean_array_fget_borrowed(v_xs_916_, v_i_918_);
v___x_923_ = lean_name_eq(v___x_922_, v_v_917_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = lean_unsigned_to_nat(1u);
v___x_925_ = lean_nat_add(v_i_918_, v___x_924_);
lean_dec(v_i_918_);
v_i_918_ = v___x_925_;
goto _start;
}
else
{
lean_object* v___x_927_; 
v___x_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_927_, 0, v_i_918_);
return v___x_927_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5_spec__7___boxed(lean_object* v_xs_928_, lean_object* v_v_929_, lean_object* v_i_930_){
_start:
{
lean_object* v_res_931_; 
v_res_931_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5_spec__7(v_xs_928_, v_v_929_, v_i_930_);
lean_dec(v_v_929_);
lean_dec_ref(v_xs_928_);
return v_res_931_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5(lean_object* v_xs_932_, lean_object* v_v_933_){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_unsigned_to_nat(0u);
v___x_935_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5_spec__7(v_xs_932_, v_v_933_, v___x_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5___boxed(lean_object* v_xs_936_, lean_object* v_v_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5(v_xs_936_, v_v_937_);
lean_dec(v_v_937_);
lean_dec_ref(v_xs_936_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4(lean_object* v_xs_939_, lean_object* v_v_940_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4_spec__5(v_xs_939_, v_v_940_);
if (!lean_is_scalar(v___x_941_))
{
lean_object* v_val_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_950_; 
v_val_943_ = lean_ctor_get(v___x_941_, 0);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_950_ == 0)
{
v___x_945_ = v___x_941_;
v_isShared_946_ = v_isSharedCheck_950_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_val_943_);
lean_dec(v___x_941_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_950_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_948_; 
if (v_isShared_946_ == 0)
{
v___x_948_ = v___x_945_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_val_943_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
}
else
{
lean_object* v___x_942_; 
v___x_942_ = lean_box(0);
return v___x_942_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4___boxed(lean_object* v_xs_951_, lean_object* v_v_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4(v_xs_951_, v_v_952_);
lean_dec(v_v_952_);
lean_dec_ref(v_xs_951_);
return v_res_953_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_getRecArgInfo_spec__6(lean_object* v_i_954_, lean_object* v___x_955_, lean_object* v_as_956_, size_t v_i_957_, size_t v_stop_958_){
_start:
{
uint8_t v___x_963_; 
v___x_963_ = lean_usize_dec_eq(v_i_957_, v_stop_958_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_964_ = lean_array_uget_borrowed(v_as_956_, v_i_957_);
v___x_965_ = l_Lean_Expr_isFVar(v___x_964_);
if (v___x_965_ == 0)
{
uint8_t v___x_966_; 
v___x_966_ = lean_nat_dec_lt(v_i_954_, v___x_955_);
if (v___x_966_ == 0)
{
goto v___jp_959_;
}
else
{
return v___x_966_;
}
}
else
{
goto v___jp_959_;
}
}
else
{
uint8_t v___x_967_; 
v___x_967_ = 0;
return v___x_967_;
}
v___jp_959_:
{
size_t v___x_960_; size_t v___x_961_; 
v___x_960_ = ((size_t)1ULL);
v___x_961_ = lean_usize_add(v_i_957_, v___x_960_);
v_i_957_ = v___x_961_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_getRecArgInfo_spec__6___boxed(lean_object* v_i_968_, lean_object* v___x_969_, lean_object* v_as_970_, lean_object* v_i_971_, lean_object* v_stop_972_){
_start:
{
size_t v_i_boxed_973_; size_t v_stop_boxed_974_; uint8_t v_res_975_; lean_object* v_r_976_; 
v_i_boxed_973_ = lean_unbox_usize(v_i_971_);
lean_dec(v_i_971_);
v_stop_boxed_974_ = lean_unbox_usize(v_stop_972_);
lean_dec(v_stop_972_);
v_res_975_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_getRecArgInfo_spec__6(v_i_968_, v___x_969_, v_as_970_, v_i_boxed_973_, v_stop_boxed_974_);
lean_dec_ref(v_as_970_);
lean_dec(v___x_969_);
lean_dec(v_i_968_);
v_r_976_ = lean_box(v_res_975_);
return v_r_976_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg(lean_object* v_as_977_, lean_object* v_a_978_, lean_object* v_x_979_){
_start:
{
lean_object* v_zero_980_; uint8_t v_isZero_981_; 
v_zero_980_ = lean_unsigned_to_nat(0u);
v_isZero_981_ = lean_nat_dec_eq(v_x_979_, v_zero_980_);
if (v_isZero_981_ == 1)
{
lean_dec(v_x_979_);
return v_isZero_981_;
}
else
{
lean_object* v_one_982_; lean_object* v_n_983_; lean_object* v___x_984_; uint8_t v___x_985_; 
v_one_982_ = lean_unsigned_to_nat(1u);
v_n_983_ = lean_nat_sub(v_x_979_, v_one_982_);
lean_dec(v_x_979_);
v___x_984_ = lean_array_fget_borrowed(v_as_977_, v_n_983_);
v___x_985_ = lean_expr_eqv(v_a_978_, v___x_984_);
if (v___x_985_ == 0)
{
v_x_979_ = v_n_983_;
goto _start;
}
else
{
lean_dec(v_n_983_);
return v_isZero_981_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_as_987_, lean_object* v_a_988_, lean_object* v_x_989_){
_start:
{
uint8_t v_res_990_; lean_object* v_r_991_; 
v_res_990_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg(v_as_987_, v_a_988_, v_x_989_);
lean_dec_ref(v_a_988_);
lean_dec_ref(v_as_987_);
v_r_991_ = lean_box(v_res_990_);
return v_r_991_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3(lean_object* v_as_992_, lean_object* v_i_993_){
_start:
{
lean_object* v___x_994_; uint8_t v___x_995_; 
v___x_994_ = lean_array_get_size(v_as_992_);
v___x_995_ = lean_nat_dec_lt(v_i_993_, v___x_994_);
if (v___x_995_ == 0)
{
uint8_t v___x_996_; 
lean_dec(v_i_993_);
v___x_996_ = 1;
return v___x_996_;
}
else
{
lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_997_ = lean_array_fget_borrowed(v_as_992_, v_i_993_);
lean_inc(v_i_993_);
v___x_998_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg(v_as_992_, v___x_997_, v_i_993_);
if (v___x_998_ == 0)
{
lean_dec(v_i_993_);
return v___x_998_;
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = lean_unsigned_to_nat(1u);
v___x_1000_ = lean_nat_add(v_i_993_, v___x_999_);
lean_dec(v_i_993_);
v_i_993_ = v___x_1000_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3___boxed(lean_object* v_as_1002_, lean_object* v_i_1003_){
_start:
{
uint8_t v_res_1004_; lean_object* v_r_1005_; 
v_res_1004_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3(v_as_1002_, v_i_1003_);
lean_dec_ref(v_as_1002_);
v_r_1005_ = lean_box(v_res_1004_);
return v_r_1005_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3(lean_object* v_as_1006_){
_start:
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = lean_unsigned_to_nat(0u);
v___x_1008_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3(v_as_1006_, v___x_1007_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3___boxed(lean_object* v_as_1009_){
_start:
{
uint8_t v_res_1010_; lean_object* v_r_1011_; 
v_res_1010_ = l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3(v_as_1009_);
lean_dec_ref(v_as_1009_);
v_r_1011_ = lean_box(v_res_1010_);
return v_r_1011_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__1(void){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1013_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__0));
v___x_1014_ = l_Lean_stringToMessageData(v___x_1013_);
return v___x_1014_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__3(void){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__2));
v___x_1017_ = l_Lean_stringToMessageData(v___x_1016_);
return v___x_1017_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__5(void){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__4));
v___x_1020_ = l_Lean_stringToMessageData(v___x_1019_);
return v___x_1020_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__7(void){
_start:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1022_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__6));
v___x_1023_ = lean_unsigned_to_nat(59u);
v___x_1024_ = lean_unsigned_to_nat(96u);
v___x_1025_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__1));
v___x_1026_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0));
v___x_1027_ = l_mkPanicMessageWithDecl(v___x_1026_, v___x_1025_, v___x_1024_, v___x_1023_, v___x_1022_);
return v___x_1027_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__9(void){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__8));
v___x_1030_ = l_Lean_stringToMessageData(v___x_1029_);
return v___x_1030_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__11(void){
_start:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1032_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__10));
v___x_1033_ = l_Lean_stringToMessageData(v___x_1032_);
return v___x_1033_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__13(void){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1035_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__12));
v___x_1036_ = l_Lean_stringToMessageData(v___x_1035_);
return v___x_1036_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__15(void){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1038_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__14));
v___x_1039_ = l_Lean_stringToMessageData(v___x_1038_);
return v___x_1039_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__17(void){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1041_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__16));
v___x_1042_ = l_Lean_stringToMessageData(v___x_1041_);
return v___x_1042_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__19(void){
_start:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1044_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__18));
v___x_1045_ = l_Lean_stringToMessageData(v___x_1044_);
return v___x_1045_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__21(void){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1047_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__20));
v___x_1048_ = l_Lean_stringToMessageData(v___x_1047_);
return v___x_1048_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__23(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__22));
v___x_1051_ = l_Lean_stringToMessageData(v___x_1050_);
return v___x_1051_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__26(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__25));
v___x_1056_ = l_Lean_stringToMessageData(v___x_1055_);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__28(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1058_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__27));
v___x_1059_ = lean_unsigned_to_nat(2u);
v___x_1060_ = lean_unsigned_to_nat(68u);
v___x_1061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__1));
v___x_1062_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0));
v___x_1063_ = l_mkPanicMessageWithDecl(v___x_1062_, v___x_1061_, v___x_1060_, v___x_1059_, v___x_1058_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__30(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__29));
v___x_1066_ = l_Lean_stringToMessageData(v___x_1065_);
return v___x_1066_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__32(void){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__31));
v___x_1069_ = l_Lean_stringToMessageData(v___x_1068_);
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__34(void){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__33));
v___x_1072_ = l_Lean_stringToMessageData(v___x_1071_);
return v___x_1072_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfo___closed__36(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1074_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__35));
v___x_1075_ = l_Lean_stringToMessageData(v___x_1074_);
return v___x_1075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfo(lean_object* v_fnName_1076_, lean_object* v_fixedParamPerm_1077_, lean_object* v_xs_1078_, lean_object* v_i_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1103_; lean_object* v___y_1104_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v___y_1205_; lean_object* v___y_1206_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v_lower_1211_; lean_object* v_upper_1212_; lean_object* v___y_1231_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; uint8_t v___x_1285_; 
v___x_1196_ = lean_array_get_size(v_fixedParamPerm_1077_);
v___x_1197_ = lean_array_get_size(v_xs_1078_);
v___x_1285_ = lean_nat_dec_eq(v___x_1196_, v___x_1197_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; 
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___x_1286_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__28, &l_Lean_Elab_Structural_getRecArgInfo___closed__28_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__28);
return l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2(v___x_1286_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
}
else
{
uint8_t v___x_1289_; 
v___x_1289_ = lean_nat_dec_lt(v_i_1079_, v___x_1197_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___x_1290_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__30, &l_Lean_Elab_Structural_getRecArgInfo___closed__30_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__30);
v___x_1291_ = lean_unsigned_to_nat(1u);
v___x_1292_ = lean_nat_add(v_i_1079_, v___x_1291_);
lean_dec(v_i_1079_);
v___x_1293_ = l_Nat_reprFast(v___x_1292_);
lean_dec(v___x_1292_);
v___x_1294_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
v___x_1295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
v___x_1296_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1290_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
v___x_1297_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__32, &l_Lean_Elab_Structural_getRecArgInfo___closed__32_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__32);
v___x_1298_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1296_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
v___x_1299_ = l_Nat_reprFast(v___x_1197_);
v___x_1300_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
v___x_1301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
v___x_1302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1298_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__34, &l_Lean_Elab_Structural_getRecArgInfo___closed__34_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__34);
v___x_1304_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1302_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1304_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
}
else
{
uint8_t v___x_1307_; 
v___x_1307_ = l_Lean_Elab_FixedParamPerm_isFixed(v_fixedParamPerm_1077_, v_i_1079_);
if (v___x_1307_ == 0)
{
v___y_1271_ = v_a_1080_;
v___y_1272_ = v_a_1081_;
v___y_1273_ = v_a_1082_;
v___y_1274_ = v_a_1083_;
goto v___jp_1270_;
}
else
{
lean_object* v___x_1308_; lean_object* v___y_1309_; uint8_t v___y_1310_; uint8_t v_tag_1311_; 
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___x_1308_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__36, &l_Lean_Elab_Structural_getRecArgInfo___closed__36_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__36);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1308_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
v___y_1309_ = _res.v0;
v___y_1310_ = _res.v1;
}
v_tag_1311_ = 1;
struct lean_results_1 _res = {v___y_1309_, v_tag_1311_};
return _res;
}
}
}
v___jp_1085_:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__1, &l_Lean_Elab_Structural_getRecArgInfo___closed__1_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1090_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
}
v___jp_1093_:
{
uint8_t v___x_1105_; 
v___x_1105_ = l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3(v___y_1104_);
if (v___x_1105_ == 0)
{
lean_object* v_name_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1102_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v___y_1095_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_name_1106_ = lean_ctor_get(v___y_1101_, 0);
lean_inc(v_name_1106_);
lean_dec_ref(v___y_1101_);
v___x_1107_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__3, &l_Lean_Elab_Structural_getRecArgInfo___closed__3_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__3);
v___x_1108_ = l_Lean_MessageData_ofName(v_name_1106_);
v___x_1109_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1107_);
lean_ctor_set(v___x_1109_, 1, v___x_1108_);
v___x_1110_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__5, &l_Lean_Elab_Structural_getRecArgInfo___closed__5_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__5);
v___x_1111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = l_Lean_indentExpr(v___y_1099_);
v___x_1113_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1111_);
lean_ctor_set(v___x_1113_, 1, v___x_1112_);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1113_, v___y_1097_, v___y_1096_, v___y_1103_, v___y_1094_);
}
else
{
lean_object* v___x_1116_; lean_object* v___y_1117_; uint8_t v___y_1118_; 
v___x_1116_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_fixedParamPerm_1077_, v_xs_1078_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f(v___x_1116_, v___y_1104_, v___y_1097_, v___y_1096_, v___y_1103_, v___y_1094_);
v___y_1117_ = _res.v0;
v___y_1118_ = _res.v1;
}
if (v___y_1118_ == 0)
{
if (!lean_is_scalar(v___y_1117_))
{
lean_object* v_val_1168_; lean_object* v_fst_1169_; lean_object* v_snd_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1194_; 
lean_dec_ref(v___x_1116_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1102_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v___y_1095_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_val_1168_ = lean_ctor_get(v___y_1117_, 0);
lean_inc(v_val_1168_);
lean_dec_ref_known(v___y_1117_, 1);
v_fst_1169_ = lean_ctor_get(v_val_1168_, 0);
v_snd_1170_ = lean_ctor_get(v_val_1168_, 1);
v_isSharedCheck_1194_ = !lean_is_exclusive(v_val_1168_);
if (v_isSharedCheck_1194_ == 0)
{
v___x_1172_ = v_val_1168_;
v_isShared_1173_ = v_isSharedCheck_1194_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_snd_1170_);
lean_inc(v_fst_1169_);
lean_dec(v_val_1168_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1194_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v_name_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1178_; 
v_name_1174_ = lean_ctor_get(v___y_1101_, 0);
lean_inc(v_name_1174_);
lean_dec_ref(v___y_1101_);
v___x_1175_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__3, &l_Lean_Elab_Structural_getRecArgInfo___closed__3_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__3);
v___x_1176_ = l_Lean_MessageData_ofName(v_name_1174_);
if (v_isShared_1173_ == 0)
{
lean_ctor_set_tag(v___x_1172_, 8);
lean_ctor_set(v___x_1172_, 1, v___x_1176_);
lean_ctor_set(v___x_1172_, 0, v___x_1175_);
v___x_1178_ = v___x_1172_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v___x_1175_);
lean_ctor_set(v_reuseFailAlloc_1193_, 1, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1179_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__17, &l_Lean_Elab_Structural_getRecArgInfo___closed__17_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__17);
v___x_1180_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1178_);
lean_ctor_set(v___x_1180_, 1, v___x_1179_);
v___x_1181_ = l_Lean_indentExpr(v___y_1099_);
v___x_1182_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1180_);
lean_ctor_set(v___x_1182_, 1, v___x_1181_);
v___x_1183_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__19, &l_Lean_Elab_Structural_getRecArgInfo___closed__19_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__19);
v___x_1184_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1182_);
lean_ctor_set(v___x_1184_, 1, v___x_1183_);
v___x_1185_ = l_Lean_indentExpr(v_fst_1169_);
v___x_1186_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1184_);
lean_ctor_set(v___x_1186_, 1, v___x_1185_);
v___x_1187_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__21, &l_Lean_Elab_Structural_getRecArgInfo___closed__21_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__21);
v___x_1188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1186_);
lean_ctor_set(v___x_1188_, 1, v___x_1187_);
v___x_1189_ = l_Lean_indentExpr(v_snd_1170_);
v___x_1190_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1188_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1190_, v___y_1097_, v___y_1096_, v___y_1103_, v___y_1094_);
}
}
}
else
{
lean_object* v___y_1119_; uint8_t v___y_1120_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadParamDep_x3f(v___x_1116_, v___y_1098_, v___y_1097_, v___y_1096_, v___y_1103_, v___y_1094_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
lean_dec_ref(v___x_1116_);
if (v___y_1120_ == 0)
{
if (!lean_is_scalar(v___y_1119_))
{
lean_object* v_val_1143_; lean_object* v_fst_1144_; lean_object* v_snd_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1166_; 
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v___y_1095_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_val_1143_ = lean_ctor_get(v___y_1119_, 0);
lean_inc(v_val_1143_);
lean_dec_ref_known(v___y_1119_, 1);
v_fst_1144_ = lean_ctor_get(v_val_1143_, 0);
v_snd_1145_ = lean_ctor_get(v_val_1143_, 1);
v_isSharedCheck_1166_ = !lean_is_exclusive(v_val_1143_);
if (v_isSharedCheck_1166_ == 0)
{
v___x_1147_ = v_val_1143_;
v_isShared_1148_ = v_isSharedCheck_1166_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_snd_1145_);
lean_inc(v_fst_1144_);
lean_dec(v_val_1143_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1166_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1152_; 
v___x_1149_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__9, &l_Lean_Elab_Structural_getRecArgInfo___closed__9_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__9);
v___x_1150_ = l_Lean_indentExpr(v___y_1099_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set_tag(v___x_1147_, 8);
lean_ctor_set(v___x_1147_, 1, v___x_1150_);
lean_ctor_set(v___x_1147_, 0, v___x_1149_);
v___x_1152_ = v___x_1147_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v___x_1149_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v___x_1150_);
v___x_1152_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1153_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__11, &l_Lean_Elab_Structural_getRecArgInfo___closed__11_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__11);
v___x_1154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1152_);
lean_ctor_set(v___x_1154_, 1, v___x_1153_);
v___x_1155_ = l_Lean_indentExpr(v_fst_1144_);
v___x_1156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1154_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
v___x_1157_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__13, &l_Lean_Elab_Structural_getRecArgInfo___closed__13_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__13);
v___x_1158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1156_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
v___x_1159_ = l_Lean_indentExpr(v_snd_1145_);
v___x_1160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1158_);
lean_ctor_set(v___x_1160_, 1, v___x_1159_);
v___x_1161_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__15, &l_Lean_Elab_Structural_getRecArgInfo___closed__15_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__15);
v___x_1162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1160_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1162_, v___y_1097_, v___y_1096_, v___y_1103_, v___y_1094_);
}
}
}
else
{
lean_object* v_name_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1140_; 
lean_dec_ref(v___y_1099_);
v_name_1121_ = lean_ctor_get(v___y_1101_, 0);
v_isSharedCheck_1140_ = !lean_is_exclusive(v___y_1101_);
if (v_isSharedCheck_1140_ == 0)
{
lean_object* v_unused_1141_; lean_object* v_unused_1142_; 
v_unused_1141_ = lean_ctor_get(v___y_1101_, 2);
lean_dec(v_unused_1141_);
v_unused_1142_ = lean_ctor_get(v___y_1101_, 1);
lean_dec(v_unused_1142_);
v___x_1123_ = v___y_1101_;
v_isShared_1124_ = v_isSharedCheck_1140_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_name_1121_);
lean_dec(v___y_1101_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1140_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1125_ = lean_array_mk(v___y_1100_);
v___x_1126_ = l_Array_idxOf_x3f___at___00Lean_Elab_Structural_getRecArgInfo_spec__4(v___x_1125_, v_name_1121_);
lean_dec(v_name_1121_);
lean_dec_ref(v___x_1125_);
if (lean_obj_tag(v___x_1126_) == 1)
{
lean_object* v_val_1127_; size_t v_sz_1128_; size_t v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1133_; 
v_val_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_val_1127_);
lean_dec_ref_known(v___x_1126_, 1);
v_sz_1128_ = lean_array_size(v___y_1104_);
v___x_1129_ = ((size_t)0ULL);
v___x_1130_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5(v_xs_1078_, v_sz_1128_, v___x_1129_, v___y_1104_);
v___x_1131_ = l_Lean_Elab_Structural_IndGroupInfo_ofInductiveVal(v___y_1095_);
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 2, v___y_1098_);
lean_ctor_set(v___x_1123_, 1, v___y_1102_);
lean_ctor_set(v___x_1123_, 0, v___x_1131_);
v___x_1133_ = v___x_1123_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v___x_1131_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v___y_1102_);
lean_ctor_set(v_reuseFailAlloc_1136_, 2, v___y_1098_);
v___x_1133_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1134_; uint8_t v_tag_1135_; 
v___x_1134_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1134_, 0, v_fnName_1076_);
lean_ctor_set(v___x_1134_, 1, v_fixedParamPerm_1077_);
lean_ctor_set(v___x_1134_, 2, v_i_1079_);
lean_ctor_set(v___x_1134_, 3, v___x_1130_);
lean_ctor_set(v___x_1134_, 4, v___x_1133_);
lean_ctor_set(v___x_1134_, 5, v_val_1127_);
v_tag_1135_ = 0;
struct lean_results_1 _res = {v___x_1134_, v_tag_1135_};
return _res;
}
}
else
{
lean_object* v___x_1137_; 
lean_dec(v___x_1126_);
lean_del_object(v___x_1123_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v___y_1095_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___x_1137_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__7, &l_Lean_Elab_Structural_getRecArgInfo___closed__7_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__7);
return l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__2(v___x_1137_, v___y_1097_, v___y_1096_, v___y_1103_, v___y_1094_);
}
}
}
}
else
{
uint8_t v_tag_1167_; 
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v___y_1095_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_tag_1167_ = 1;
struct lean_results_1 _res = {v___y_1119_, v_tag_1167_};
return _res;
}
}
}
else
{
uint8_t v_tag_1195_; 
lean_dec_ref(v___x_1116_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v___y_1095_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_tag_1195_ = 1;
struct lean_results_1 _res = {v___y_1117_, v_tag_1195_};
return _res;
}
}
}
v___jp_1198_:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1213_ = l_Array_toSubarray___redArg(v___y_1202_, v_lower_1211_, v_upper_1212_);
v___x_1214_ = l_Subarray_copy___redArg(v___x_1213_);
v___x_1215_ = lean_array_get_size(v___x_1214_);
v___x_1216_ = lean_nat_dec_lt(v___y_1199_, v___x_1215_);
lean_dec(v___y_1199_);
if (v___x_1216_ == 0)
{
v___y_1094_ = v___y_1200_;
v___y_1095_ = v___y_1206_;
v___y_1096_ = v___y_1207_;
v___y_1097_ = v___y_1208_;
v___y_1098_ = v___y_1201_;
v___y_1099_ = v___y_1209_;
v___y_1100_ = v___y_1203_;
v___y_1101_ = v___y_1204_;
v___y_1102_ = v___y_1210_;
v___y_1103_ = v___y_1205_;
v___y_1104_ = v___x_1214_;
goto v___jp_1093_;
}
else
{
if (v___x_1216_ == 0)
{
v___y_1094_ = v___y_1200_;
v___y_1095_ = v___y_1206_;
v___y_1096_ = v___y_1207_;
v___y_1097_ = v___y_1208_;
v___y_1098_ = v___y_1201_;
v___y_1099_ = v___y_1209_;
v___y_1100_ = v___y_1203_;
v___y_1101_ = v___y_1204_;
v___y_1102_ = v___y_1210_;
v___y_1103_ = v___y_1205_;
v___y_1104_ = v___x_1214_;
goto v___jp_1093_;
}
else
{
size_t v___x_1217_; size_t v___x_1218_; uint8_t v___x_1219_; 
v___x_1217_ = ((size_t)0ULL);
v___x_1218_ = lean_usize_of_nat(v___x_1215_);
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_getRecArgInfo_spec__6(v_i_1079_, v___x_1197_, v___x_1214_, v___x_1217_, v___x_1218_);
if (v___x_1219_ == 0)
{
v___y_1094_ = v___y_1200_;
v___y_1095_ = v___y_1206_;
v___y_1096_ = v___y_1207_;
v___y_1097_ = v___y_1208_;
v___y_1098_ = v___y_1201_;
v___y_1099_ = v___y_1209_;
v___y_1100_ = v___y_1203_;
v___y_1101_ = v___y_1204_;
v___y_1102_ = v___y_1210_;
v___y_1103_ = v___y_1205_;
v___y_1104_ = v___x_1214_;
goto v___jp_1093_;
}
else
{
lean_object* v_name_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
lean_dec_ref(v___x_1214_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1206_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1201_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_name_1220_ = lean_ctor_get(v___y_1204_, 0);
lean_inc(v_name_1220_);
lean_dec_ref(v___y_1204_);
v___x_1221_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__3, &l_Lean_Elab_Structural_getRecArgInfo___closed__3_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__3);
v___x_1222_ = l_Lean_MessageData_ofName(v_name_1220_);
v___x_1223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1221_);
lean_ctor_set(v___x_1223_, 1, v___x_1222_);
v___x_1224_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__23, &l_Lean_Elab_Structural_getRecArgInfo___closed__23_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__23);
v___x_1225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1223_);
lean_ctor_set(v___x_1225_, 1, v___x_1224_);
v___x_1226_ = l_Lean_indentExpr(v___y_1209_);
v___x_1227_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1225_);
lean_ctor_set(v___x_1227_, 1, v___x_1226_);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1227_, v___y_1208_, v___y_1207_, v___y_1205_, v___y_1200_);
}
}
}
}
v___jp_1230_:
{
lean_object* v_toConstantVal_1239_; lean_object* v_numParams_1240_; lean_object* v_all_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; 
v_toConstantVal_1239_ = lean_ctor_get(v___y_1234_, 0);
lean_inc_ref(v_toConstantVal_1239_);
v_numParams_1240_ = lean_ctor_get(v___y_1234_, 1);
v_all_1241_ = lean_ctor_get(v___y_1234_, 3);
lean_inc(v_all_1241_);
v___x_1242_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1240_);
lean_inc_ref(v___y_1238_);
v___x_1243_ = l_Array_toSubarray___redArg(v___y_1238_, v___x_1242_, v_numParams_1240_);
v___x_1244_ = l_Subarray_copy___redArg(v___x_1243_);
v___x_1245_ = lean_array_get_size(v___y_1238_);
v___x_1246_ = lean_nat_dec_le(v_numParams_1240_, v___x_1242_);
if (v___x_1246_ == 0)
{
lean_inc(v_numParams_1240_);
v___y_1199_ = v___x_1242_;
v___y_1200_ = v___y_1231_;
v___y_1201_ = v___x_1244_;
v___y_1202_ = v___y_1238_;
v___y_1203_ = v_all_1241_;
v___y_1204_ = v_toConstantVal_1239_;
v___y_1205_ = v___y_1237_;
v___y_1206_ = v___y_1234_;
v___y_1207_ = v___y_1233_;
v___y_1208_ = v___y_1232_;
v___y_1209_ = v___y_1235_;
v___y_1210_ = v___y_1236_;
v_lower_1211_ = v_numParams_1240_;
v_upper_1212_ = v___x_1245_;
goto v___jp_1198_;
}
else
{
v___y_1199_ = v___x_1242_;
v___y_1200_ = v___y_1231_;
v___y_1201_ = v___x_1244_;
v___y_1202_ = v___y_1238_;
v___y_1203_ = v_all_1241_;
v___y_1204_ = v_toConstantVal_1239_;
v___y_1205_ = v___y_1237_;
v___y_1206_ = v___y_1234_;
v___y_1207_ = v___y_1233_;
v___y_1208_ = v___y_1232_;
v___y_1209_ = v___y_1235_;
v___y_1210_ = v___y_1236_;
v_lower_1211_ = v___x_1242_;
v_upper_1212_ = v___x_1245_;
goto v___jp_1198_;
}
}
v___jp_1247_:
{
lean_object* v___x_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v___x_1253_ = l_Lean_LocalDecl_type(v___y_1248_);
lean_dec_ref(v___y_1248_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_1253_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
lean_object* v___x_1256_; 
v___x_1256_ = l_Lean_Expr_getAppFn(v___y_1254_);
if (lean_ptr_tag(v___x_1256_) == 4)
{
lean_object* v_declName_1257_; lean_object* v_us_1258_; lean_object* v___x_1259_; lean_object* v_env_1260_; uint8_t v___x_1261_; lean_object* v___x_1262_; 
v_declName_1257_ = lean_ctor_get(v___x_1256_, 0);
lean_inc(v_declName_1257_);
v_us_1258_ = lean_ctor_get(v___x_1256_, 1);
lean_inc(v_us_1258_);
lean_dec_ref_known(v___x_1256_, 2);
v___x_1259_ = lean_st_ref_get(v___y_1252_);
v_env_1260_ = lean_ctor_get(v___x_1259_, 0);
lean_inc_ref(v_env_1260_);
lean_dec(v___x_1259_);
v___x_1261_ = 0;
v___x_1262_ = l_Lean_Environment_find_x3f(v_env_1260_, v_declName_1257_, v___x_1261_);
lean_dec(v_declName_1257_);
lean_dec_ref(v_env_1260_);
if (!lean_is_scalar(v___x_1262_))
{
lean_object* v_val_1263_; 
v_val_1263_ = lean_ctor_get(v___x_1262_, 0);
lean_inc(v_val_1263_);
lean_dec_ref_known(v___x_1262_, 1);
if (lean_obj_tag(v_val_1263_) == 5)
{
lean_object* v_val_1264_; uint8_t v___x_1265_; 
v_val_1264_ = lean_ctor_get(v_val_1263_, 0);
lean_inc_ref(v_val_1264_);
lean_dec_ref_known(v_val_1263_, 1);
v___x_1265_ = l_Lean_Expr_isApp(v___y_1254_);
if (v___x_1265_ == 0)
{
lean_object* v___x_1266_; 
v___x_1266_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfo___closed__24));
v___y_1231_ = v___y_1252_;
v___y_1232_ = v___y_1249_;
v___y_1233_ = v___y_1250_;
v___y_1234_ = v_val_1264_;
v___y_1235_ = v___y_1254_;
v___y_1236_ = v_us_1258_;
v___y_1237_ = v___y_1251_;
v___y_1238_ = v___x_1266_;
goto v___jp_1230_;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = l_Lean_Expr_getAppNumArgs(v___y_1254_);
v___x_1268_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1267_, v___y_1254_);
lean_dec(v___x_1267_);
v___y_1231_ = v___y_1252_;
v___y_1232_ = v___y_1249_;
v___y_1233_ = v___y_1250_;
v___y_1234_ = v_val_1264_;
v___y_1235_ = v___y_1254_;
v___y_1236_ = v_us_1258_;
v___y_1237_ = v___y_1251_;
v___y_1238_ = v___x_1268_;
goto v___jp_1230_;
}
}
else
{
lean_dec(v_val_1263_);
lean_dec(v_us_1258_);
lean_dec(v___y_1254_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___y_1086_ = v___y_1249_;
v___y_1087_ = v___y_1250_;
v___y_1088_ = v___y_1251_;
v___y_1089_ = v___y_1252_;
goto v___jp_1085_;
}
}
else
{
lean_dec(v_us_1258_);
lean_dec(v___y_1254_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___y_1086_ = v___y_1249_;
v___y_1087_ = v___y_1250_;
v___y_1088_ = v___y_1251_;
v___y_1089_ = v___y_1252_;
goto v___jp_1085_;
}
}
else
{
lean_dec_ref(v___x_1256_);
lean_dec(v___y_1254_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___y_1086_ = v___y_1249_;
v___y_1087_ = v___y_1250_;
v___y_1088_ = v___y_1251_;
v___y_1089_ = v___y_1252_;
goto v___jp_1085_;
}
}
else
{
uint8_t v_tag_1269_; 
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_tag_1269_ = 1;
struct lean_results_1 _res = {v___y_1254_, v_tag_1269_};
return _res;
}
}
v___jp_1270_:
{
lean_object* v_x_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v_x_1275_ = lean_array_fget_borrowed(v_xs_1078_, v_i_1079_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarLocalDecl___redArg(v_x_1275_, v___y_1271_, v___y_1273_, v___y_1274_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
uint8_t v___x_1278_; uint8_t v___x_1279_; 
v___x_1278_ = 0;
v___x_1279_ = l_Lean_LocalDecl_isLet(v___y_1276_, v___x_1278_);
if (v___x_1279_ == 0)
{
v___y_1248_ = v___y_1276_;
v___y_1249_ = v___y_1271_;
v___y_1250_ = v___y_1272_;
v___y_1251_ = v___y_1273_;
v___y_1252_ = v___y_1274_;
goto v___jp_1247_;
}
else
{
lean_object* v___x_1280_; lean_object* v___y_1281_; uint8_t v___y_1282_; uint8_t v_tag_1283_; 
lean_dec(v___y_1276_);
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v___x_1280_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfo___closed__26, &l_Lean_Elab_Structural_getRecArgInfo___closed__26_once, _init_l_Lean_Elab_Structural_getRecArgInfo___closed__26);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_1280_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1281_, v_tag_1283_};
return _res;
}
}
else
{
uint8_t v_tag_1284_; 
lean_dec(v_i_1079_);
lean_dec_ref(v_fixedParamPerm_1077_);
lean_dec(v_fnName_1076_);
v_tag_1284_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1284_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfo___boxed(lean_object* v_fnName_1312_, lean_object* v_fixedParamPerm_1313_, lean_object* v_xs_1314_, lean_object* v_i_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_getRecArgInfo(v_fnName_1312_, v_fixedParamPerm_1313_, v_xs_1314_, v_i_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v_res_1321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1321_, 0, _res.v0);
}
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec_ref(v_a_1316_);
lean_dec_ref(v_xs_1314_);
return v_res_1321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0(lean_object* v_00_u03b1_1322_, lean_object* v_msg_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v_msg_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___boxed(lean_object* v_00_u03b1_1331_, lean_object* v_msg_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v_res_1338_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0(v_00_u03b1_1331_, v_msg_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_);
v_res_1338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1338_, 0, _res.v0);
}
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
return v_res_1338_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4(lean_object* v_as_1339_, lean_object* v_a_1340_, lean_object* v_x_1341_, lean_object* v_x_1342_){
_start:
{
uint8_t v___x_1343_; 
v___x_1343_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___redArg(v_as_1339_, v_a_1340_, v_x_1341_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4___boxed(lean_object* v_as_1344_, lean_object* v_a_1345_, lean_object* v_x_1346_, lean_object* v_x_1347_){
_start:
{
uint8_t v_res_1348_; lean_object* v_r_1349_; 
v_res_1348_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3_spec__3_spec__4(v_as_1344_, v_a_1345_, v_x_1346_, v_x_1347_);
lean_dec_ref(v_a_1345_);
lean_dec_ref(v_as_1344_);
v_r_1349_ = lean_box(v_res_1348_);
return v_r_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__0(lean_object* v___x_1350_, lean_object* v_e_1351_){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1352_ = l_Lean_indentD(v_e_1351_);
v___x_1353_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1350_);
lean_ctor_set(v___x_1353_, 1, v___x_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfos___lam__1(lean_object* v_val_1354_, lean_object* v_fnName_1355_, lean_object* v_fixedParamPerm_1356_, lean_object* v_args_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v___y_1363_; uint8_t v___y_1364_; 
{
struct lean_results_1 _res = l_Lean_Elab_TerminationMeasure_structuralArg(v_val_1354_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
return l_Lean_Elab_Structural_getRecArgInfo(v_fnName_1355_, v_fixedParamPerm_1356_, v_args_1357_, v___y_1363_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
}
else
{
uint8_t v_tag_1367_; 
lean_dec_ref(v_fixedParamPerm_1356_);
lean_dec(v_fnName_1355_);
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1363_, v_tag_1367_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__1___boxed(lean_object* v_val_1368_, lean_object* v_fnName_1369_, lean_object* v_fixedParamPerm_1370_, lean_object* v_args_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_getRecArgInfos___lam__1(v_val_1368_, v_fnName_1369_, v_fixedParamPerm_1370_, v_args_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
v_res_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1377_, 0, _res.v0);
}
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec_ref(v_args_1371_);
return v_res_1377_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__0));
v___x_1380_ = l_Lean_stringToMessageData(v___x_1379_);
return v___x_1380_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__2));
v___x_1383_ = l_Lean_stringToMessageData(v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg(lean_object* v_upperBound_1389_, lean_object* v_fnName_1390_, lean_object* v_fixedParamPerm_1391_, lean_object* v_args_1392_, lean_object* v_a_1393_, lean_object* v_b_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v_fst_1401_; lean_object* v_snd_1402_; uint8_t v___x_1408_; 
v___x_1408_ = lean_nat_dec_lt(v_a_1393_, v_upperBound_1389_);
if (v___x_1408_ == 0)
{
uint8_t v_tag_1409_; 
lean_dec(v_a_1393_);
lean_dec_ref(v_fixedParamPerm_1391_);
lean_dec(v_fnName_1390_);
v_tag_1409_ = 0;
struct lean_results_1 _res = {v_b_1394_, v_tag_1409_};
return _res;
}
else
{
lean_object* v_fst_1410_; lean_object* v_snd_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1441_; 
v_fst_1410_ = lean_ctor_get(v_b_1394_, 0);
v_snd_1411_ = lean_ctor_get(v_b_1394_, 1);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_b_1394_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1413_ = v_b_1394_;
v_isShared_1414_ = v_isSharedCheck_1441_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_snd_1411_);
lean_inc(v_fst_1410_);
lean_dec(v_b_1394_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1441_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v___y_1415_; uint8_t v___y_1416_; 
lean_inc(v_a_1393_);
lean_inc_ref(v_fixedParamPerm_1391_);
lean_inc(v_fnName_1390_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_getRecArgInfo(v_fnName_1390_, v_fixedParamPerm_1391_, v_args_1392_, v_a_1393_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v___x_1417_; 
lean_del_object(v___x_1413_);
v___x_1417_ = lean_array_push(v_fst_1410_, v___y_1415_);
v_fst_1401_ = v___x_1417_;
v_snd_1402_ = v_snd_1411_;
goto v___jp_1400_;
}
else
{
uint8_t v___x_1418_; 
v___x_1418_ = l_Lean_Exception_isInterrupt(v___y_1415_);
if (v___x_1418_ == 0)
{
uint8_t v___x_1419_; 
lean_inc(v___y_1415_);
v___x_1419_ = l_Lean_Exception_isRuntime(v___y_1415_);
if (v___x_1419_ == 0)
{
lean_object* v___y_1420_; uint8_t v___y_1421_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyParam(v_args_1392_, v_a_1393_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
lean_object* v___x_1422_; lean_object* v___x_1424_; 
v___x_1422_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__1);
if (v_isShared_1414_ == 0)
{
lean_ctor_set_tag(v___x_1413_, 8);
lean_ctor_set(v___x_1413_, 1, v___y_1420_);
lean_ctor_set(v___x_1413_, 0, v___x_1422_);
v___x_1424_ = v___x_1413_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1437_, 1, v___y_1420_);
v___x_1424_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1425_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_prettyParameterSet_spec__0___closed__1);
v___x_1426_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1424_);
lean_ctor_set(v___x_1426_, 1, v___x_1425_);
lean_inc(v_fnName_1390_);
v___x_1427_ = l_Lean_MessageData_ofName(v_fnName_1390_);
v___x_1428_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1426_);
lean_ctor_set(v___x_1428_, 1, v___x_1427_);
v___x_1429_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3);
v___x_1430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1428_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
v___x_1431_ = l_Lean_Exception_toMessageData(v___y_1415_);
lean_dec(v___y_1415_);
v___x_1432_ = l_Lean_indentD(v___x_1431_);
v___x_1433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1430_);
lean_ctor_set(v___x_1433_, 1, v___x_1432_);
v___x_1434_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1434_, 0, v_snd_1411_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
v___x_1435_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__6));
v___x_1436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1434_);
lean_ctor_set(v___x_1436_, 1, v___x_1435_);
v_fst_1401_ = v_fst_1410_;
v_snd_1402_ = v___x_1436_;
goto v___jp_1400_;
}
}
else
{
uint8_t v_tag_1438_; 
lean_dec(v___y_1415_);
lean_del_object(v___x_1413_);
lean_dec(v_snd_1411_);
lean_dec(v_fst_1410_);
lean_dec(v_a_1393_);
lean_dec_ref(v_fixedParamPerm_1391_);
lean_dec(v_fnName_1390_);
v_tag_1438_ = 1;
struct lean_results_1 _res = {v___y_1420_, v_tag_1438_};
return _res;
}
}
else
{
uint8_t v_tag_1439_; 
lean_del_object(v___x_1413_);
lean_dec(v_snd_1411_);
lean_dec(v_fst_1410_);
lean_dec(v_a_1393_);
lean_dec_ref(v_fixedParamPerm_1391_);
lean_dec(v_fnName_1390_);
v_tag_1439_ = 1;
struct lean_results_1 _res = {v___y_1415_, v_tag_1439_};
return _res;
}
}
else
{
uint8_t v_tag_1440_; 
lean_del_object(v___x_1413_);
lean_dec(v_snd_1411_);
lean_dec(v_fst_1410_);
lean_dec(v_a_1393_);
lean_dec_ref(v_fixedParamPerm_1391_);
lean_dec(v_fnName_1390_);
v_tag_1440_ = 1;
struct lean_results_1 _res = {v___y_1415_, v_tag_1440_};
return _res;
}
}
}
}
v___jp_1400_:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1403_, 0, v_fst_1401_);
lean_ctor_set(v___x_1403_, 1, v_snd_1402_);
v___x_1404_ = lean_unsigned_to_nat(1u);
v___x_1405_ = lean_nat_add(v_a_1393_, v___x_1404_);
lean_dec(v_a_1393_);
v_a_1393_ = v___x_1405_;
v_b_1394_ = v___x_1403_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___boxed(lean_object* v_upperBound_1442_, lean_object* v_fnName_1443_, lean_object* v_fixedParamPerm_1444_, lean_object* v_args_1445_, lean_object* v_a_1446_, lean_object* v_b_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v_res_1453_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg(v_upperBound_1442_, v_fnName_1443_, v_fixedParamPerm_1444_, v_args_1445_, v_a_1446_, v_b_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v_res_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1453_, 0, _res.v0);
}
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec_ref(v_args_1445_);
lean_dec(v_upperBound_1442_);
return v_res_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(lean_object* v_cls_1455_, lean_object* v_msg_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v_ref_1462_; lean_object* v___y_1463_; uint8_t v___y_1464_; lean_object* v___x_1465_; lean_object* v_traceState_1466_; lean_object* v_env_1467_; lean_object* v_nextMacroScope_1468_; lean_object* v_ngen_1469_; lean_object* v_auxDeclNGen_1470_; lean_object* v_cache_1471_; lean_object* v_recordedDeps_1472_; lean_object* v_messages_1473_; lean_object* v_infoState_1474_; lean_object* v_snapshotTasks_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1503_; 
v_ref_1462_ = lean_ctor_get(v___y_1459_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Elab_Structural_prettyParam_spec__0(v_msg_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_);
v___y_1463_ = _res.v0;
v___y_1464_ = _res.v1;
}
v___x_1465_ = lean_st_ref_take(v___y_1460_);
v_traceState_1466_ = lean_ctor_get(v___x_1465_, 4);
v_env_1467_ = lean_ctor_get(v___x_1465_, 0);
v_nextMacroScope_1468_ = lean_ctor_get(v___x_1465_, 1);
v_ngen_1469_ = lean_ctor_get(v___x_1465_, 2);
v_auxDeclNGen_1470_ = lean_ctor_get(v___x_1465_, 3);
v_cache_1471_ = lean_ctor_get(v___x_1465_, 5);
v_recordedDeps_1472_ = lean_ctor_get(v___x_1465_, 6);
v_messages_1473_ = lean_ctor_get(v___x_1465_, 7);
v_infoState_1474_ = lean_ctor_get(v___x_1465_, 8);
v_snapshotTasks_1475_ = lean_ctor_get(v___x_1465_, 9);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1477_ = v___x_1465_;
v_isShared_1478_ = v_isSharedCheck_1503_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_snapshotTasks_1475_);
lean_inc(v_infoState_1474_);
lean_inc(v_messages_1473_);
lean_inc(v_recordedDeps_1472_);
lean_inc(v_cache_1471_);
lean_inc(v_traceState_1466_);
lean_inc(v_auxDeclNGen_1470_);
lean_inc(v_ngen_1469_);
lean_inc(v_nextMacroScope_1468_);
lean_inc(v_env_1467_);
lean_dec(v___x_1465_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1503_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
uint64_t v_tid_1479_; lean_object* v_traces_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1502_; 
v_tid_1479_ = lean_ctor_get_uint64(v_traceState_1466_, sizeof(void*)*1);
v_traces_1480_ = lean_ctor_get(v_traceState_1466_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v_traceState_1466_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1482_ = v_traceState_1466_;
v_isShared_1483_ = v_isSharedCheck_1502_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_traces_1480_);
lean_dec(v_traceState_1466_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1502_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; double v___x_1486_; uint8_t v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1495_; 
v___x_1484_ = lean_box(0);
v___x_1485_ = lean_box(0);
v___x_1486_ = lean_float_of_bits(0ULL);
v___x_1487_ = 0;
v___x_1488_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___closed__0));
v___x_1489_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1489_, 0, v_cls_1455_);
lean_ctor_set(v___x_1489_, 1, v___x_1485_);
lean_ctor_set(v___x_1489_, 2, v___x_1488_);
lean_ctor_set_float(v___x_1489_, sizeof(void*)*3, v___x_1486_);
lean_ctor_set_float(v___x_1489_, sizeof(void*)*3 + 8, v___x_1486_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*3 + 16, v___x_1487_);
v___x_1490_ = ((lean_object*)(l_Lean_Elab_Structural_prettyParameterSet___closed__0));
v___x_1491_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1489_);
lean_ctor_set(v___x_1491_, 1, v___y_1463_);
lean_ctor_set(v___x_1491_, 2, v___x_1490_);
lean_inc(v_ref_1462_);
v___x_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1492_, 0, v_ref_1462_);
lean_ctor_set(v___x_1492_, 1, v___x_1491_);
v___x_1493_ = l_Lean_PersistentArray_push___redArg(v_traces_1480_, v___x_1492_);
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 0, v___x_1493_);
v___x_1495_ = v___x_1482_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v___x_1493_);
lean_ctor_set_uint64(v_reuseFailAlloc_1501_, sizeof(void*)*1, v_tid_1479_);
v___x_1495_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
lean_object* v___x_1497_; 
if (v_isShared_1478_ == 0)
{
lean_ctor_set(v___x_1477_, 4, v___x_1495_);
v___x_1497_ = v___x_1477_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_env_1467_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_nextMacroScope_1468_);
lean_ctor_set(v_reuseFailAlloc_1500_, 2, v_ngen_1469_);
lean_ctor_set(v_reuseFailAlloc_1500_, 3, v_auxDeclNGen_1470_);
lean_ctor_set(v_reuseFailAlloc_1500_, 4, v___x_1495_);
lean_ctor_set(v_reuseFailAlloc_1500_, 5, v_cache_1471_);
lean_ctor_set(v_reuseFailAlloc_1500_, 6, v_recordedDeps_1472_);
lean_ctor_set(v_reuseFailAlloc_1500_, 7, v_messages_1473_);
lean_ctor_set(v_reuseFailAlloc_1500_, 8, v_infoState_1474_);
lean_ctor_set(v_reuseFailAlloc_1500_, 9, v_snapshotTasks_1475_);
v___x_1497_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
lean_object* v___x_1498_; uint8_t v_tag_1499_; 
v___x_1498_ = lean_st_ref_put(v___y_1460_, v___x_1497_);
v_tag_1499_ = 0;
struct lean_results_1 _res = {v___x_1484_, v_tag_1499_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___boxed(lean_object* v_cls_1504_, lean_object* v_msg_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(v_cls_1504_, v_msg_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
v_res_1511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1511_, 0, _res.v0);
}
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
return v_res_1511_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__0));
v___x_1514_ = l_Lean_stringToMessageData(v___x_1513_);
return v___x_1514_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__2(void){
_start:
{
lean_object* v___x_1515_; lean_object* v___f_1516_; 
v___x_1515_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__1, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__1_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__1);
v___f_1516_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_getRecArgInfos___lam__0), 2, 1);
lean_closure_set(v___f_1516_, 0, v___x_1515_);
return v___f_1516_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0___closed__0));
v___x_1518_ = l_Lean_stringToMessageData(v___x_1517_);
return v___x_1518_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__5(void){
_start:
{
lean_object* v_report_1521_; lean_object* v_recArgInfos_1522_; lean_object* v___x_1523_; 
v_report_1521_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3);
v_recArgInfos_1522_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4));
v___x_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1523_, 0, v_recArgInfos_1522_);
lean_ctor_set(v___x_1523_, 1, v_report_1521_);
return v___x_1523_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12(void){
_start:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1534_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9));
v___x_1535_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__11));
v___x_1536_ = l_Lean_Name_append(v___x_1535_, v___x_1534_);
return v___x_1536_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__14(void){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1538_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__13));
v___x_1539_ = l_Lean_stringToMessageData(v___x_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfos___lam__2(lean_object* v_termMeasure_x3f_1540_, lean_object* v_fixedParamPerm_1541_, lean_object* v_xs_1542_, lean_object* v_fnName_1543_, lean_object* v_ys_1544_, lean_object* v_x_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
if (lean_obj_tag(v_termMeasure_x3f_1540_) == 1)
{
lean_object* v_val_1551_; lean_object* v_ref_1552_; lean_object* v_toCold_1553_; lean_object* v_currRecDepth_1554_; lean_object* v_ref_1555_; uint16_t v_optionFlags_1556_; uint8_t v_suppressElabErrors_1557_; uint8_t v_checkDeprecated_1558_; uint8_t v_isRecordingDeps_1559_; lean_object* v___f_1560_; lean_object* v_args_1561_; lean_object* v___f_1562_; lean_object* v_ref_1563_; lean_object* v___x_1564_; lean_object* v___y_1565_; uint8_t v___y_1566_; 
v_val_1551_ = lean_ctor_get(v_termMeasure_x3f_1540_, 0);
lean_inc(v_val_1551_);
lean_dec_ref_known(v_termMeasure_x3f_1540_, 1);
v_ref_1552_ = lean_ctor_get(v_val_1551_, 0);
lean_inc(v_ref_1552_);
v_toCold_1553_ = lean_ctor_get(v___y_1548_, 0);
v_currRecDepth_1554_ = lean_ctor_get(v___y_1548_, 1);
v_ref_1555_ = lean_ctor_get(v___y_1548_, 2);
v_optionFlags_1556_ = lean_ctor_get_uint16(v___y_1548_, sizeof(void*)*3);
v_suppressElabErrors_1557_ = lean_ctor_get_uint8(v___y_1548_, sizeof(void*)*3 + 2);
v_checkDeprecated_1558_ = lean_ctor_get_uint8(v___y_1548_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1559_ = lean_ctor_get_uint8(v___y_1548_, sizeof(void*)*3 + 4);
v___f_1560_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__2, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__2_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__2);
lean_inc_ref(v_fixedParamPerm_1541_);
v_args_1561_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_fixedParamPerm_1541_, v_xs_1542_, v_ys_1544_);
v___f_1562_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_getRecArgInfos___lam__1___boxed), 9, 4);
lean_closure_set(v___f_1562_, 0, v_val_1551_);
lean_closure_set(v___f_1562_, 1, v_fnName_1543_);
lean_closure_set(v___f_1562_, 2, v_fixedParamPerm_1541_);
lean_closure_set(v___f_1562_, 3, v_args_1561_);
v_ref_1563_ = l_Lean_replaceRef(v_ref_1552_, v_ref_1555_);
lean_dec(v_ref_1552_);
lean_inc(v_currRecDepth_1554_);
lean_inc_ref(v_toCold_1553_);
v___x_1564_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1564_, 0, v_toCold_1553_);
lean_ctor_set(v___x_1564_, 1, v_currRecDepth_1554_);
lean_ctor_set(v___x_1564_, 2, v_ref_1563_);
lean_ctor_set_uint16(v___x_1564_, sizeof(void*)*3, v_optionFlags_1556_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 2, v_suppressElabErrors_1557_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 3, v_checkDeprecated_1558_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*3 + 4, v_isRecordingDeps_1559_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_1562_, v___f_1560_, v___y_1546_, v___y_1547_, v___x_1564_, v___y_1549_);
v___y_1565_ = _res.v0;
v___y_1566_ = _res.v1;
}
lean_dec_ref_known(v___x_1564_, 3);
if (v___y_1566_ == 0)
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v_tag_1572_; 
v___x_1567_ = lean_unsigned_to_nat(1u);
v___x_1568_ = lean_mk_empty_array_with_capacity(v___x_1567_);
v___x_1569_ = lean_array_push(v___x_1568_, v___y_1565_);
v___x_1570_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3);
v___x_1571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1569_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___x_1571_, v_tag_1572_};
return _res;
}
else
{
uint8_t v_tag_1573_; 
v_tag_1573_ = 1;
struct lean_results_1 _res = {v___y_1565_, v_tag_1573_};
return _res;
}
}
else
{
lean_object* v_args_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___y_1578_; uint8_t v___y_1579_; 
lean_dec(v_termMeasure_x3f_1540_);
lean_inc_ref(v_fixedParamPerm_1541_);
v_args_1574_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_fixedParamPerm_1541_, v_xs_1542_, v_ys_1544_);
v___x_1575_ = lean_array_get_size(v_args_1574_);
v___x_1576_ = lean_unsigned_to_nat(0u);
v___x_1577_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__5, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__5_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__5);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg(v___x_1575_, v_fnName_1543_, v_fixedParamPerm_1541_, v_args_1574_, v___x_1576_, v___x_1577_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
lean_dec_ref(v_args_1574_);
if (v___y_1579_ == 0)
{
lean_object* v_fst_1580_; lean_object* v_snd_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1602_; 
v_fst_1580_ = lean_ctor_get(v___y_1578_, 0);
v_snd_1581_ = lean_ctor_get(v___y_1578_, 1);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___y_1578_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1583_ = v___y_1578_;
v_isShared_1584_ = v_isSharedCheck_1602_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_snd_1581_);
lean_inc(v_fst_1580_);
lean_dec(v___y_1578_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1602_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v_toCold_1590_; lean_object* v_options_1591_; uint8_t v_hasTrace_1592_; 
v_toCold_1590_ = lean_ctor_get(v___y_1548_, 0);
v_options_1591_ = lean_ctor_get(v_toCold_1590_, 2);
v_hasTrace_1592_ = lean_ctor_get_uint8(v_options_1591_, sizeof(void*)*1);
if (v_hasTrace_1592_ == 0)
{
goto v___jp_1585_;
}
else
{
lean_object* v_inheritedTraceOptions_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; uint8_t v___x_1596_; 
v_inheritedTraceOptions_1593_ = lean_ctor_get(v_toCold_1590_, 11);
v___x_1594_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9));
v___x_1595_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12);
v___x_1596_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1593_, v_options_1591_, v___x_1595_);
if (v___x_1596_ == 0)
{
goto v___jp_1585_;
}
else
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___y_1599_; uint8_t v___y_1600_; 
v___x_1597_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__14, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__14_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__14);
lean_inc(v_snd_1581_);
v___x_1598_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1597_);
lean_ctor_set(v___x_1598_, 1, v_snd_1581_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(v___x_1594_, v___x_1598_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
v___y_1599_ = _res.v0;
v___y_1600_ = _res.v1;
}
if (v___y_1600_ == 0)
{
lean_dec(v___y_1599_);
goto v___jp_1585_;
}
else
{
uint8_t v_tag_1601_; 
lean_del_object(v___x_1583_);
lean_dec(v_snd_1581_);
lean_dec(v_fst_1580_);
v_tag_1601_ = 1;
struct lean_results_1 _res = {v___y_1599_, v_tag_1601_};
return _res;
}
}
}
v___jp_1585_:
{
lean_object* v___x_1587_; 
if (v_isShared_1584_ == 0)
{
v___x_1587_ = v___x_1583_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_fst_1580_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_snd_1581_);
v___x_1587_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
uint8_t v_tag_1588_; 
v_tag_1588_ = 0;
struct lean_results_1 _res = {v___x_1587_, v_tag_1588_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_1578_, v___y_1579_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___lam__2___boxed(lean_object* v_termMeasure_x3f_1603_, lean_object* v_fixedParamPerm_1604_, lean_object* v_xs_1605_, lean_object* v_fnName_1606_, lean_object* v_ys_1607_, lean_object* v_x_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_){
_start:
{
lean_object* v_res_1614_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_getRecArgInfos___lam__2(v_termMeasure_x3f_1603_, v_fixedParamPerm_1604_, v_xs_1605_, v_fnName_1606_, v_ys_1607_, v_x_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v_res_1614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1614_, 0, _res.v0);
}
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec_ref(v_x_1608_);
lean_dec_ref(v_xs_1605_);
return v_res_1614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_getRecArgInfos(lean_object* v_fnName_1615_, lean_object* v_fixedParamPerm_1616_, lean_object* v_xs_1617_, lean_object* v_value_1618_, lean_object* v_termMeasure_x3f_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_){
_start:
{
lean_object* v___f_1625_; uint8_t v___x_1626_; 
v___f_1625_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___boxed), 11, 4);
lean_closure_set(v___f_1625_, 0, v_termMeasure_x3f_1619_);
lean_closure_set(v___f_1625_, 1, v_fixedParamPerm_1616_);
lean_closure_set(v___f_1625_, 2, v_xs_1617_);
lean_closure_set(v___f_1625_, 3, v_fnName_1615_);
v___x_1626_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(v_value_1618_, v___f_1625_, v___x_1626_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_getRecArgInfos___boxed(lean_object* v_fnName_1629_, lean_object* v_fixedParamPerm_1630_, lean_object* v_xs_1631_, lean_object* v_value_1632_, lean_object* v_termMeasure_x3f_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v_res_1639_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_getRecArgInfos(v_fnName_1629_, v_fixedParamPerm_1630_, v_xs_1631_, v_value_1632_, v_termMeasure_x3f_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
v_res_1639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1639_, 0, _res.v0);
}
lean_dec(v_a_1637_);
lean_dec_ref(v_a_1636_);
lean_dec(v_a_1635_);
lean_dec_ref(v_a_1634_);
return v_res_1639_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1(lean_object* v_upperBound_1640_, lean_object* v_fnName_1641_, lean_object* v_fixedParamPerm_1642_, lean_object* v_args_1643_, lean_object* v_inst_1644_, lean_object* v_R_1645_, lean_object* v_a_1646_, lean_object* v_b_1647_, lean_object* v_c_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg(v_upperBound_1640_, v_fnName_1641_, v_fixedParamPerm_1642_, v_args_1643_, v_a_1646_, v_b_1647_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___boxed(lean_object* v_upperBound_1656_, lean_object* v_fnName_1657_, lean_object* v_fixedParamPerm_1658_, lean_object* v_args_1659_, lean_object* v_inst_1660_, lean_object* v_R_1661_, lean_object* v_a_1662_, lean_object* v_b_1663_, lean_object* v_c_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
lean_object* v_res_1670_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1(v_upperBound_1656_, v_fnName_1657_, v_fixedParamPerm_1658_, v_args_1659_, v_inst_1660_, v_R_1661_, v_a_1662_, v_b_1663_, v_c_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
v_res_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1670_, 0, _res.v0);
}
lean_dec(v___y_1668_);
lean_dec_ref(v___y_1667_);
lean_dec(v___y_1666_);
lean_dec_ref(v___y_1665_);
lean_dec_ref(v_args_1659_);
lean_dec(v_upperBound_1656_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2_spec__7___redArg(lean_object* v_x_1671_, lean_object* v_x_1672_){
_start:
{
if (!lean_is_scalar(v_x_1672_))
{
lean_object* v_key_1673_; lean_object* v_value_1674_; lean_object* v_tail_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1698_; 
v_key_1673_ = lean_ctor_get(v_x_1672_, 0);
v_value_1674_ = lean_ctor_get(v_x_1672_, 1);
v_tail_1675_ = lean_ctor_get(v_x_1672_, 2);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_x_1672_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1677_ = v_x_1672_;
v_isShared_1678_ = v_isSharedCheck_1698_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_tail_1675_);
lean_inc(v_value_1674_);
lean_inc(v_key_1673_);
lean_dec(v_x_1672_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1698_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1679_; uint64_t v___x_1680_; uint64_t v___x_1681_; uint64_t v___x_1682_; uint64_t v_fold_1683_; uint64_t v___x_1684_; uint64_t v___x_1685_; uint64_t v___x_1686_; size_t v___x_1687_; size_t v___x_1688_; size_t v___x_1689_; size_t v___x_1690_; size_t v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1679_ = lean_array_get_size(v_x_1671_);
v___x_1680_ = lean_uint64_of_nat(v_key_1673_);
v___x_1681_ = 32ULL;
v___x_1682_ = lean_uint64_shift_right(v___x_1680_, v___x_1681_);
v_fold_1683_ = lean_uint64_xor(v___x_1680_, v___x_1682_);
v___x_1684_ = 16ULL;
v___x_1685_ = lean_uint64_shift_right(v_fold_1683_, v___x_1684_);
v___x_1686_ = lean_uint64_xor(v_fold_1683_, v___x_1685_);
v___x_1687_ = lean_uint64_to_usize(v___x_1686_);
v___x_1688_ = lean_usize_of_nat(v___x_1679_);
v___x_1689_ = ((size_t)1ULL);
v___x_1690_ = lean_usize_sub(v___x_1688_, v___x_1689_);
v___x_1691_ = lean_usize_land(v___x_1687_, v___x_1690_);
v___x_1692_ = lean_array_uget_borrowed(v_x_1671_, v___x_1691_);
lean_inc(v___x_1692_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 2, v___x_1692_);
v___x_1694_ = v___x_1677_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_key_1673_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v_value_1674_);
lean_ctor_set(v_reuseFailAlloc_1697_, 2, v___x_1692_);
v___x_1694_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_array_uset(v_x_1671_, v___x_1691_, v___x_1694_);
v_x_1671_ = v___x_1695_;
v_x_1672_ = v_tail_1675_;
goto _start;
}
}
}
else
{
return v_x_1671_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1699_, lean_object* v_source_1700_, lean_object* v_target_1701_){
_start:
{
lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1702_ = lean_array_get_size(v_source_1700_);
v___x_1703_ = lean_nat_dec_lt(v_i_1699_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_dec_ref(v_source_1700_);
lean_dec(v_i_1699_);
return v_target_1701_;
}
else
{
lean_object* v_xs_1704_; lean_object* v_es_1705_; lean_object* v___x_1706_; lean_object* v_source_1707_; lean_object* v_target_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v_xs_1704_ = lean_ensure_exclusive_array(v_source_1700_);
v_es_1705_ = lean_array_fget_borrowed(v_xs_1704_, v_i_1699_);
v___x_1706_ = lean_box(0);
v_source_1707_ = lean_array_fset_exclusive_no_dec(v_xs_1704_, v_i_1699_, v___x_1706_);
v_target_1708_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2_spec__7___redArg(v_target_1701_, v_es_1705_);
v___x_1709_ = lean_unsigned_to_nat(1u);
v___x_1710_ = lean_nat_add(v_i_1699_, v___x_1709_);
lean_dec(v_i_1699_);
v_i_1699_ = v___x_1710_;
v_source_1700_ = v_source_1707_;
v_target_1701_ = v_target_1708_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1___redArg(lean_object* v_data_1712_){
_start:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v_nbuckets_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1713_ = lean_array_get_size(v_data_1712_);
v___x_1714_ = lean_unsigned_to_nat(2u);
v_nbuckets_1715_ = lean_nat_mul(v___x_1713_, v___x_1714_);
v___x_1716_ = lean_unsigned_to_nat(0u);
v___x_1717_ = lean_box(0);
v___x_1718_ = lean_mk_array(v_nbuckets_1715_, v___x_1717_);
v___x_1719_ = lean_array_propagate_mark(v_data_1712_, v___x_1718_);
v___x_1720_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2___redArg(v___x_1716_, v_data_1712_, v___x_1719_);
return v___x_1720_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg(lean_object* v_a_1721_, lean_object* v_x_1722_){
_start:
{
if (!lean_is_scalar(v_x_1722_))
{
lean_object* v_key_1724_; lean_object* v_tail_1725_; uint8_t v___x_1726_; 
v_key_1724_ = lean_ctor_get(v_x_1722_, 0);
v_tail_1725_ = lean_ctor_get(v_x_1722_, 2);
v___x_1726_ = lean_nat_dec_eq(v_key_1724_, v_a_1721_);
if (v___x_1726_ == 0)
{
v_x_1722_ = v_tail_1725_;
goto _start;
}
else
{
return v___x_1726_;
}
}
else
{
uint8_t v___x_1723_; 
v___x_1723_ = 0;
return v___x_1723_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg___boxed(lean_object* v_a_1728_, lean_object* v_x_1729_){
_start:
{
uint8_t v_res_1730_; lean_object* v_r_1731_; 
v_res_1730_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg(v_a_1728_, v_x_1729_);
lean_dec(v_x_1729_);
lean_dec(v_a_1728_);
v_r_1731_ = lean_box(v_res_1730_);
return v_r_1731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0___redArg(lean_object* v_m_1732_, lean_object* v_a_1733_, lean_object* v_b_1734_){
_start:
{
lean_object* v_size_1735_; lean_object* v_buckets_1736_; lean_object* v___x_1737_; uint64_t v___x_1738_; uint64_t v___x_1739_; uint64_t v___x_1740_; uint64_t v_fold_1741_; uint64_t v___x_1742_; uint64_t v___x_1743_; uint64_t v___x_1744_; size_t v___x_1745_; size_t v___x_1746_; size_t v___x_1747_; size_t v___x_1748_; size_t v___x_1749_; lean_object* v_bkt_1750_; uint8_t v___x_1751_; 
v_size_1735_ = lean_ctor_get(v_m_1732_, 0);
v_buckets_1736_ = lean_ctor_get(v_m_1732_, 1);
v___x_1737_ = lean_array_get_size(v_buckets_1736_);
v___x_1738_ = lean_uint64_of_nat(v_a_1733_);
v___x_1739_ = 32ULL;
v___x_1740_ = lean_uint64_shift_right(v___x_1738_, v___x_1739_);
v_fold_1741_ = lean_uint64_xor(v___x_1738_, v___x_1740_);
v___x_1742_ = 16ULL;
v___x_1743_ = lean_uint64_shift_right(v_fold_1741_, v___x_1742_);
v___x_1744_ = lean_uint64_xor(v_fold_1741_, v___x_1743_);
v___x_1745_ = lean_uint64_to_usize(v___x_1744_);
v___x_1746_ = lean_usize_of_nat(v___x_1737_);
v___x_1747_ = ((size_t)1ULL);
v___x_1748_ = lean_usize_sub(v___x_1746_, v___x_1747_);
v___x_1749_ = lean_usize_land(v___x_1745_, v___x_1748_);
v_bkt_1750_ = lean_array_uget_borrowed(v_buckets_1736_, v___x_1749_);
v___x_1751_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg(v_a_1733_, v_bkt_1750_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1772_; 
lean_inc_ref(v_buckets_1736_);
lean_inc(v_size_1735_);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_m_1732_);
if (v_isSharedCheck_1772_ == 0)
{
lean_object* v_unused_1773_; lean_object* v_unused_1774_; 
v_unused_1773_ = lean_ctor_get(v_m_1732_, 1);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_m_1732_, 0);
lean_dec(v_unused_1774_);
v___x_1753_ = v_m_1732_;
v_isShared_1754_ = v_isSharedCheck_1772_;
goto v_resetjp_1752_;
}
else
{
lean_dec(v_m_1732_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1772_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1755_; lean_object* v_size_x27_1756_; lean_object* v___x_1757_; lean_object* v_buckets_x27_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1755_ = lean_unsigned_to_nat(1u);
v_size_x27_1756_ = lean_nat_add(v_size_1735_, v___x_1755_);
lean_dec(v_size_1735_);
lean_inc(v_bkt_1750_);
v___x_1757_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1757_, 0, v_a_1733_);
lean_ctor_set(v___x_1757_, 1, v_b_1734_);
lean_ctor_set(v___x_1757_, 2, v_bkt_1750_);
v_buckets_x27_1758_ = lean_array_uset(v_buckets_1736_, v___x_1749_, v___x_1757_);
v___x_1759_ = lean_unsigned_to_nat(4u);
v___x_1760_ = lean_nat_mul(v_size_x27_1756_, v___x_1759_);
v___x_1761_ = lean_unsigned_to_nat(3u);
v___x_1762_ = lean_nat_div(v___x_1760_, v___x_1761_);
lean_dec(v___x_1760_);
v___x_1763_ = lean_array_get_size(v_buckets_x27_1758_);
v___x_1764_ = lean_nat_dec_le(v___x_1762_, v___x_1763_);
lean_dec(v___x_1762_);
if (v___x_1764_ == 0)
{
lean_object* v_val_1765_; lean_object* v___x_1767_; 
v_val_1765_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1___redArg(v_buckets_x27_1758_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 1, v_val_1765_);
lean_ctor_set(v___x_1753_, 0, v_size_x27_1756_);
v___x_1767_ = v___x_1753_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v_size_x27_1756_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v_val_1765_);
v___x_1767_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
return v___x_1767_;
}
}
else
{
lean_object* v___x_1770_; 
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 1, v_buckets_x27_1758_);
lean_ctor_set(v___x_1753_, 0, v_size_x27_1756_);
v___x_1770_ = v___x_1753_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_size_x27_1756_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_buckets_x27_1758_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
else
{
lean_dec(v_b_1734_);
lean_dec(v_a_1733_);
return v_m_1732_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__1(lean_object* v_as_1775_, size_t v_sz_1776_, size_t v_i_1777_, lean_object* v_b_1778_){
_start:
{
uint8_t v___x_1779_; 
v___x_1779_ = lean_usize_dec_lt(v_i_1777_, v_sz_1776_);
if (v___x_1779_ == 0)
{
return v_b_1778_;
}
else
{
lean_object* v_a_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; size_t v___x_1783_; size_t v___x_1784_; 
v_a_1780_ = lean_array_uget_borrowed(v_as_1775_, v_i_1777_);
v___x_1781_ = lean_box(0);
lean_inc(v_a_1780_);
v___x_1782_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0___redArg(v_b_1778_, v_a_1780_, v___x_1781_);
v___x_1783_ = ((size_t)1ULL);
v___x_1784_ = lean_usize_add(v_i_1777_, v___x_1783_);
v_i_1777_ = v___x_1784_;
v_b_1778_ = v___x_1782_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__1___boxed(lean_object* v_as_1786_, lean_object* v_sz_1787_, lean_object* v_i_1788_, lean_object* v_b_1789_){
_start:
{
size_t v_sz_boxed_1790_; size_t v_i_boxed_1791_; lean_object* v_res_1792_; 
v_sz_boxed_1790_ = lean_unbox_usize(v_sz_1787_);
lean_dec(v_sz_1787_);
v_i_boxed_1791_ = lean_unbox_usize(v_i_1788_);
lean_dec(v_i_1788_);
v_res_1792_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__1(v_as_1786_, v_sz_boxed_1790_, v_i_boxed_1791_, v_b_1789_);
lean_dec_ref(v_as_1786_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__2(lean_object* v_as_1793_, size_t v_sz_1794_, size_t v_i_1795_, lean_object* v_b_1796_){
_start:
{
uint8_t v___x_1797_; 
v___x_1797_ = lean_usize_dec_lt(v_i_1795_, v_sz_1794_);
if (v___x_1797_ == 0)
{
return v_b_1796_;
}
else
{
lean_object* v_a_1798_; lean_object* v_indicesPos_1799_; size_t v_sz_1800_; size_t v___x_1801_; lean_object* v___x_1802_; size_t v___x_1803_; size_t v___x_1804_; 
v_a_1798_ = lean_array_uget_borrowed(v_as_1793_, v_i_1795_);
v_indicesPos_1799_ = lean_ctor_get(v_a_1798_, 3);
v_sz_1800_ = lean_array_size(v_indicesPos_1799_);
v___x_1801_ = ((size_t)0ULL);
v___x_1802_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__1(v_indicesPos_1799_, v_sz_1800_, v___x_1801_, v_b_1796_);
v___x_1803_ = ((size_t)1ULL);
v___x_1804_ = lean_usize_add(v_i_1795_, v___x_1803_);
v_i_1795_ = v___x_1804_;
v_b_1796_ = v___x_1802_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__2___boxed(lean_object* v_as_1806_, lean_object* v_sz_1807_, lean_object* v_i_1808_, lean_object* v_b_1809_){
_start:
{
size_t v_sz_boxed_1810_; size_t v_i_boxed_1811_; lean_object* v_res_1812_; 
v_sz_boxed_1810_ = lean_unbox_usize(v_sz_1807_);
lean_dec(v_sz_1807_);
v_i_boxed_1811_ = lean_unbox_usize(v_i_1808_);
lean_dec(v_i_1808_);
v_res_1812_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__2(v_as_1806_, v_sz_boxed_1810_, v_i_boxed_1811_, v_b_1809_);
lean_dec_ref(v_as_1806_);
return v_res_1812_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg(lean_object* v_m_1813_, lean_object* v_a_1814_){
_start:
{
lean_object* v_buckets_1815_; lean_object* v___x_1816_; uint64_t v___x_1817_; uint64_t v___x_1818_; uint64_t v___x_1819_; uint64_t v_fold_1820_; uint64_t v___x_1821_; uint64_t v___x_1822_; uint64_t v___x_1823_; size_t v___x_1824_; size_t v___x_1825_; size_t v___x_1826_; size_t v___x_1827_; size_t v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v_buckets_1815_ = lean_ctor_get(v_m_1813_, 1);
v___x_1816_ = lean_array_get_size(v_buckets_1815_);
v___x_1817_ = lean_uint64_of_nat(v_a_1814_);
v___x_1818_ = 32ULL;
v___x_1819_ = lean_uint64_shift_right(v___x_1817_, v___x_1818_);
v_fold_1820_ = lean_uint64_xor(v___x_1817_, v___x_1819_);
v___x_1821_ = 16ULL;
v___x_1822_ = lean_uint64_shift_right(v_fold_1820_, v___x_1821_);
v___x_1823_ = lean_uint64_xor(v_fold_1820_, v___x_1822_);
v___x_1824_ = lean_uint64_to_usize(v___x_1823_);
v___x_1825_ = lean_usize_of_nat(v___x_1816_);
v___x_1826_ = ((size_t)1ULL);
v___x_1827_ = lean_usize_sub(v___x_1825_, v___x_1826_);
v___x_1828_ = lean_usize_land(v___x_1824_, v___x_1827_);
v___x_1829_ = lean_array_uget_borrowed(v_buckets_1815_, v___x_1828_);
v___x_1830_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg(v_a_1814_, v___x_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg___boxed(lean_object* v_m_1831_, lean_object* v_a_1832_){
_start:
{
uint8_t v_res_1833_; lean_object* v_r_1834_; 
v_res_1833_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg(v_m_1831_, v_a_1832_);
lean_dec(v_a_1832_);
lean_dec_ref(v_m_1831_);
v_r_1834_ = lean_box(v_res_1833_);
return v_r_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__4(lean_object* v___x_1835_, lean_object* v_as_1836_, size_t v_sz_1837_, size_t v_i_1838_, lean_object* v_b_1839_){
_start:
{
lean_object* v_a_1841_; uint8_t v___x_1845_; 
v___x_1845_ = lean_usize_dec_lt(v_i_1838_, v_sz_1837_);
if (v___x_1845_ == 0)
{
return v_b_1839_;
}
else
{
lean_object* v_fst_1846_; lean_object* v_snd_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1862_; 
v_fst_1846_ = lean_ctor_get(v_b_1839_, 0);
v_snd_1847_ = lean_ctor_get(v_b_1839_, 1);
v_isSharedCheck_1862_ = !lean_is_exclusive(v_b_1839_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1849_ = v_b_1839_;
v_isShared_1850_ = v_isSharedCheck_1862_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_snd_1847_);
lean_inc(v_fst_1846_);
lean_dec(v_b_1839_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1862_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v_a_1851_; lean_object* v_recArgPos_1852_; uint8_t v___x_1853_; 
v_a_1851_ = lean_array_uget_borrowed(v_as_1836_, v_i_1838_);
v_recArgPos_1852_ = lean_ctor_get(v_a_1851_, 2);
v___x_1853_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg(v___x_1835_, v_recArgPos_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; lean_object* v___x_1856_; 
lean_inc(v_a_1851_);
v___x_1854_ = lean_array_push(v_snd_1847_, v_a_1851_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 1, v___x_1854_);
v___x_1856_ = v___x_1849_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_fst_1846_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v___x_1854_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
v_a_1841_ = v___x_1856_;
goto v___jp_1840_;
}
}
else
{
lean_object* v___x_1858_; lean_object* v___x_1860_; 
lean_inc(v_a_1851_);
v___x_1858_ = lean_array_push(v_fst_1846_, v_a_1851_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 0, v___x_1858_);
v___x_1860_ = v___x_1849_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_snd_1847_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
v_a_1841_ = v___x_1860_;
goto v___jp_1840_;
}
}
}
}
v___jp_1840_:
{
size_t v___x_1842_; size_t v___x_1843_; 
v___x_1842_ = ((size_t)1ULL);
v___x_1843_ = lean_usize_add(v_i_1838_, v___x_1842_);
v_i_1838_ = v___x_1843_;
v_b_1839_ = v_a_1841_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__4___boxed(lean_object* v___x_1863_, lean_object* v_as_1864_, lean_object* v_sz_1865_, lean_object* v_i_1866_, lean_object* v_b_1867_){
_start:
{
size_t v_sz_boxed_1868_; size_t v_i_boxed_1869_; lean_object* v_res_1870_; 
v_sz_boxed_1868_ = lean_unbox_usize(v_sz_1865_);
lean_dec(v_sz_1865_);
v_i_boxed_1869_ = lean_unbox_usize(v_i_1866_);
lean_dec(v_i_1866_);
v_res_1870_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__4(v___x_1863_, v_as_1864_, v_sz_boxed_1868_, v_i_boxed_1869_, v_b_1867_);
lean_dec_ref(v_as_1864_);
lean_dec_ref(v___x_1863_);
return v_res_1870_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_nonIndicesFirst___closed__0(void){
_start:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1871_ = lean_box(0);
v___x_1872_ = lean_unsigned_to_nat(16u);
v___x_1873_ = lean_mk_array(v___x_1872_, v___x_1871_);
return v___x_1873_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_nonIndicesFirst___closed__1(void){
_start:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v_indicesPos_1876_; 
v___x_1874_ = lean_obj_once(&l_Lean_Elab_Structural_nonIndicesFirst___closed__0, &l_Lean_Elab_Structural_nonIndicesFirst___closed__0_once, _init_l_Lean_Elab_Structural_nonIndicesFirst___closed__0);
v___x_1875_ = lean_unsigned_to_nat(0u);
v_indicesPos_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_indicesPos_1876_, 0, v___x_1875_);
lean_ctor_set(v_indicesPos_1876_, 1, v___x_1874_);
return v_indicesPos_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_nonIndicesFirst(lean_object* v_recArgInfos_1879_){
_start:
{
lean_object* v_indicesPos_1880_; size_t v_sz_1881_; size_t v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v_fst_1886_; lean_object* v_snd_1887_; lean_object* v___x_1888_; 
v_indicesPos_1880_ = lean_obj_once(&l_Lean_Elab_Structural_nonIndicesFirst___closed__1, &l_Lean_Elab_Structural_nonIndicesFirst___closed__1_once, _init_l_Lean_Elab_Structural_nonIndicesFirst___closed__1);
v_sz_1881_ = lean_array_size(v_recArgInfos_1879_);
v___x_1882_ = ((size_t)0ULL);
v___x_1883_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__2(v_recArgInfos_1879_, v_sz_1881_, v___x_1882_, v_indicesPos_1880_);
v___x_1884_ = ((lean_object*)(l_Lean_Elab_Structural_nonIndicesFirst___closed__2));
v___x_1885_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_nonIndicesFirst_spec__4(v___x_1883_, v_recArgInfos_1879_, v_sz_1881_, v___x_1882_, v___x_1884_);
lean_dec_ref(v___x_1883_);
v_fst_1886_ = lean_ctor_get(v___x_1885_, 0);
lean_inc(v_fst_1886_);
v_snd_1887_ = lean_ctor_get(v___x_1885_, 1);
lean_inc(v_snd_1887_);
lean_dec_ref(v___x_1885_);
v___x_1888_ = l_Array_append___redArg(v_snd_1887_, v_fst_1886_);
lean_dec(v_fst_1886_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_nonIndicesFirst___boxed(lean_object* v_recArgInfos_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l_Lean_Elab_Structural_nonIndicesFirst(v_recArgInfos_1889_);
lean_dec_ref(v_recArgInfos_1889_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0(lean_object* v_00_u03b2_1891_, lean_object* v_m_1892_, lean_object* v_a_1893_, lean_object* v_b_1894_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0___redArg(v_m_1892_, v_a_1893_, v_b_1894_);
return v___x_1895_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3(lean_object* v_00_u03b2_1896_, lean_object* v_m_1897_, lean_object* v_a_1898_){
_start:
{
uint8_t v___x_1899_; 
v___x_1899_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___redArg(v_m_1897_, v_a_1898_);
return v___x_1899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3___boxed(lean_object* v_00_u03b2_1900_, lean_object* v_m_1901_, lean_object* v_a_1902_){
_start:
{
uint8_t v_res_1903_; lean_object* v_r_1904_; 
v_res_1903_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Elab_Structural_nonIndicesFirst_spec__3(v_00_u03b2_1900_, v_m_1901_, v_a_1902_);
lean_dec(v_a_1902_);
lean_dec_ref(v_m_1901_);
v_r_1904_ = lean_box(v_res_1903_);
return v_r_1904_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0(lean_object* v_00_u03b2_1905_, lean_object* v_a_1906_, lean_object* v_x_1907_){
_start:
{
uint8_t v___x_1908_; 
v___x_1908_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___redArg(v_a_1906_, v_x_1907_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1909_, lean_object* v_a_1910_, lean_object* v_x_1911_){
_start:
{
uint8_t v_res_1912_; lean_object* v_r_1913_; 
v_res_1912_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__0(v_00_u03b2_1909_, v_a_1910_, v_x_1911_);
lean_dec(v_x_1911_);
lean_dec(v_a_1910_);
v_r_1913_ = lean_box(v_res_1912_);
return v_r_1913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1(lean_object* v_00_u03b2_1914_, lean_object* v_data_1915_){
_start:
{
lean_object* v___x_1916_; 
v___x_1916_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1___redArg(v_data_1915_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1917_, lean_object* v_i_1918_, lean_object* v_source_1919_, lean_object* v_target_1920_){
_start:
{
lean_object* v___x_1921_; 
v___x_1921_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2___redArg(v_i_1918_, v_source_1919_, v_target_1920_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2_spec__7(lean_object* v_00_u03b2_1922_, lean_object* v_x_1923_, lean_object* v_x_1924_){
_start:
{
lean_object* v___x_1925_; 
v___x_1925_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Structural_nonIndicesFirst_spec__0_spec__1_spec__2_spec__7___redArg(v_x_1923_, v_x_1924_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__0(lean_object* v___y_1926_, lean_object* v_a_1927_, lean_object* v_toPure_1928_, uint8_t v_____do__lift_1929_){
_start:
{
if (v_____do__lift_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1930_ = lean_array_push(v___y_1926_, v_a_1927_);
v___x_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
v___x_1932_ = lean_apply_2(v_toPure_1928_, lean_box(0), v___x_1931_);
return v___x_1932_;
}
else
{
lean_object* v___x_1933_; lean_object* v___x_1934_; 
lean_dec(v_a_1927_);
v___x_1933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1933_, 0, v___y_1926_);
v___x_1934_ = lean_apply_2(v_toPure_1928_, lean_box(0), v___x_1933_);
return v___x_1934_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__0___boxed(lean_object* v___y_1935_, lean_object* v_a_1936_, lean_object* v_toPure_1937_, lean_object* v_____do__lift_1938_){
_start:
{
uint8_t v_____do__lift_158__boxed_1939_; lean_object* v_res_1940_; 
v_____do__lift_158__boxed_1939_ = lean_unbox(v_____do__lift_1938_);
v_res_1940_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__0(v___y_1935_, v_a_1936_, v_toPure_1937_, v_____do__lift_158__boxed_1939_);
return v_res_1940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__1(lean_object* v_eq_1941_, lean_object* v_a_1942_, lean_object* v_x_1943_){
_start:
{
lean_object* v___x_1944_; 
v___x_1944_ = lean_apply_2(v_eq_1941_, v_x_1943_, v_a_1942_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__2(lean_object* v_toPure_1945_, lean_object* v___x_1946_, lean_object* v_toBind_1947_, lean_object* v_eq_1948_, lean_object* v_inst_1949_, lean_object* v_a_1950_, lean_object* v_x_1951_, lean_object* v___y_1952_){
_start:
{
lean_object* v___f_1953_; lean_object* v___x_1954_; uint8_t v___x_1955_; 
lean_inc(v_toPure_1945_);
lean_inc(v_a_1950_);
lean_inc_ref(v___y_1952_);
v___f_1953_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1953_, 0, v___y_1952_);
lean_closure_set(v___f_1953_, 1, v_a_1950_);
lean_closure_set(v___f_1953_, 2, v_toPure_1945_);
v___x_1954_ = lean_array_get_size(v___y_1952_);
v___x_1955_ = lean_nat_dec_lt(v___x_1946_, v___x_1954_);
if (v___x_1955_ == 0)
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
lean_dec_ref(v___y_1952_);
lean_dec(v_a_1950_);
lean_dec_ref(v_inst_1949_);
lean_dec(v_eq_1948_);
v___x_1956_ = lean_box(v___x_1955_);
v___x_1957_ = lean_apply_2(v_toPure_1945_, lean_box(0), v___x_1956_);
v___x_1958_ = lean_apply_4(v_toBind_1947_, lean_box(0), lean_box(0), v___x_1957_, v___f_1953_);
return v___x_1958_;
}
else
{
if (v___x_1955_ == 0)
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; 
lean_dec_ref(v___y_1952_);
lean_dec(v_a_1950_);
lean_dec_ref(v_inst_1949_);
lean_dec(v_eq_1948_);
v___x_1959_ = lean_box(v___x_1955_);
v___x_1960_ = lean_apply_2(v_toPure_1945_, lean_box(0), v___x_1959_);
v___x_1961_ = lean_apply_4(v_toBind_1947_, lean_box(0), lean_box(0), v___x_1960_, v___f_1953_);
return v___x_1961_;
}
else
{
lean_object* v___f_1962_; size_t v___x_1963_; size_t v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; 
lean_dec(v_toPure_1945_);
v___f_1962_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1962_, 0, v_eq_1948_);
lean_closure_set(v___f_1962_, 1, v_a_1950_);
v___x_1963_ = ((size_t)0ULL);
v___x_1964_ = lean_usize_of_nat(v___x_1954_);
v___x_1965_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v_inst_1949_, v___f_1962_, v___y_1952_, v___x_1963_, v___x_1964_);
v___x_1966_ = lean_apply_4(v_toBind_1947_, lean_box(0), lean_box(0), v___x_1965_, v___f_1953_);
return v___x_1966_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__2___boxed(lean_object* v_toPure_1967_, lean_object* v___x_1968_, lean_object* v_toBind_1969_, lean_object* v_eq_1970_, lean_object* v_inst_1971_, lean_object* v_a_1972_, lean_object* v_x_1973_, lean_object* v___y_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__2(v_toPure_1967_, v___x_1968_, v_toBind_1969_, v_eq_1970_, v_inst_1971_, v_a_1972_, v_x_1973_, v___y_1974_);
lean_dec(v___x_1968_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__3(lean_object* v_toPure_1976_, lean_object* v_____s_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = lean_apply_2(v_toPure_1976_, lean_box(0), v_____s_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg(lean_object* v_inst_1981_, lean_object* v_eq_1982_, lean_object* v_xs_1983_){
_start:
{
lean_object* v_toApplicative_1984_; lean_object* v_toBind_1985_; lean_object* v_toPure_1986_; lean_object* v___x_1987_; lean_object* v_ret_1988_; lean_object* v___f_1989_; lean_object* v___f_1990_; size_t v_sz_1991_; size_t v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v_toApplicative_1984_ = lean_ctor_get(v_inst_1981_, 0);
v_toBind_1985_ = lean_ctor_get(v_inst_1981_, 1);
lean_inc_n(v_toBind_1985_, 2);
v_toPure_1986_ = lean_ctor_get(v_toApplicative_1984_, 1);
v___x_1987_ = lean_unsigned_to_nat(0u);
v_ret_1988_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___closed__0));
lean_inc_ref(v_inst_1981_);
lean_inc_n(v_toPure_1986_, 2);
v___f_1989_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_1989_, 0, v_toPure_1986_);
lean_closure_set(v___f_1989_, 1, v___x_1987_);
lean_closure_set(v___f_1989_, 2, v_toBind_1985_);
lean_closure_set(v___f_1989_, 3, v_eq_1982_);
lean_closure_set(v___f_1989_, 4, v_inst_1981_);
v___f_1990_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___lam__3), 2, 1);
lean_closure_set(v___f_1990_, 0, v_toPure_1986_);
v_sz_1991_ = lean_array_size(v_xs_1983_);
v___x_1992_ = ((size_t)0ULL);
v___x_1993_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1981_, v_xs_1983_, v___f_1989_, v_sz_1991_, v___x_1992_, v_ret_1988_);
v___x_1994_ = lean_apply_4(v_toBind_1985_, lean_box(0), lean_box(0), v___x_1993_, v___f_1990_);
return v___x_1994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup(lean_object* v_m_1995_, lean_object* v_00_u03b1_1996_, lean_object* v_inst_1997_, lean_object* v_eq_1998_, lean_object* v_xs_1999_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg(v_inst_1997_, v_eq_1998_, v_xs_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_inductiveGroups_spec__0(size_t v_sz_2001_, size_t v_i_2002_, lean_object* v_bs_2003_){
_start:
{
uint8_t v___x_2004_; 
v___x_2004_ = lean_usize_dec_lt(v_i_2002_, v_sz_2001_);
if (v___x_2004_ == 0)
{
return v_bs_2003_;
}
else
{
lean_object* v_v_2005_; lean_object* v_indGroupInst_2006_; lean_object* v___x_2007_; lean_object* v_bs_x27_2008_; size_t v___x_2009_; size_t v___x_2010_; lean_object* v___x_2011_; 
v_v_2005_ = lean_array_uget_borrowed(v_bs_2003_, v_i_2002_);
v_indGroupInst_2006_ = lean_ctor_get(v_v_2005_, 4);
lean_inc_ref(v_indGroupInst_2006_);
v___x_2007_ = lean_unsigned_to_nat(0u);
v_bs_x27_2008_ = lean_array_uset(v_bs_2003_, v_i_2002_, v___x_2007_);
v___x_2009_ = ((size_t)1ULL);
v___x_2010_ = lean_usize_add(v_i_2002_, v___x_2009_);
v___x_2011_ = lean_array_uset(v_bs_x27_2008_, v_i_2002_, v_indGroupInst_2006_);
v_i_2002_ = v___x_2010_;
v_bs_2003_ = v___x_2011_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_inductiveGroups_spec__0___boxed(lean_object* v_sz_2013_, lean_object* v_i_2014_, lean_object* v_bs_2015_){
_start:
{
size_t v_sz_boxed_2016_; size_t v_i_boxed_2017_; lean_object* v_res_2018_; 
v_sz_boxed_2016_ = lean_unbox_usize(v_sz_2013_);
lean_dec(v_sz_2013_);
v_i_boxed_2017_ = lean_unbox_usize(v_i_2014_);
lean_dec(v_i_2014_);
v_res_2018_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_inductiveGroups_spec__0(v_sz_boxed_2016_, v_i_boxed_2017_, v_bs_2015_);
return v_res_2018_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg(lean_object* v_eq_2019_, lean_object* v_a_2020_, lean_object* v_as_2021_, size_t v_i_2022_, size_t v_stop_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_){
_start:
{
uint8_t v___x_2029_; 
v___x_2029_ = lean_usize_dec_eq(v_i_2022_, v_stop_2023_);
if (v___x_2029_ == 0)
{
uint8_t v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2030_ = 1;
v___x_2031_ = lean_array_uget_borrowed(v_as_2021_, v_i_2022_);
lean_inc_ref(v_eq_2019_);
lean_inc(v___y_2027_);
lean_inc_ref(v___y_2026_);
lean_inc(v___y_2025_);
lean_inc_ref(v___y_2024_);
lean_inc(v_a_2020_);
lean_inc(v___x_2031_);
v___x_2032_ = lean_apply_7(v_eq_2019_, v___x_2031_, v_a_2020_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, lean_box(0));
if (lean_ptr_tag(v___x_2032_) == 0)
{
lean_object* v_a_2033_; uint8_t v___x_2034_; 
v_a_2033_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_a_2033_);
lean_dec_ref_known(v___x_2032_, 1);
v___x_2034_ = lean_unbox(v_a_2033_);
lean_dec(v_a_2033_);
if (v___x_2034_ == 0)
{
size_t v___x_2035_; size_t v___x_2036_; 
v___x_2035_ = ((size_t)1ULL);
v___x_2036_ = lean_usize_add(v_i_2022_, v___x_2035_);
v_i_2022_ = v___x_2036_;
goto _start;
}
else
{
uint8_t v_tag_2039_; lean_object* v___x_2040_; 
lean_dec(v_a_2020_);
lean_dec_ref(v_eq_2019_);
v_tag_2039_ = 0;
v___x_2040_ = lean_box(v___x_2030_);
struct lean_results_1 _res = {v___x_2040_, v_tag_2039_};
return _res;
}
}
else
{
lean_dec(v_a_2020_);
lean_dec_ref(v_eq_2019_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2032_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2032_);
lean_dec_ref(v___x_2032_);
return _res;
}
}
else
{
uint8_t v___x_2041_; uint8_t v_tag_2042_; lean_object* v___x_2043_; 
lean_dec(v_a_2020_);
lean_dec_ref(v_eq_2019_);
v___x_2041_ = 0;
v_tag_2042_ = 0;
v___x_2043_ = lean_box(v___x_2041_);
struct lean_results_1 _res = {v___x_2043_, v_tag_2042_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg___boxed(lean_object* v_eq_2044_, lean_object* v_a_2045_, lean_object* v_as_2046_, lean_object* v_i_2047_, lean_object* v_stop_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
size_t v_i_boxed_2054_; size_t v_stop_boxed_2055_; lean_object* v_res_2056_; 
v_i_boxed_2054_ = lean_unbox_usize(v_i_2047_);
lean_dec(v_i_2047_);
v_stop_boxed_2055_ = lean_unbox_usize(v_stop_2048_);
lean_dec(v_stop_2048_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg(v_eq_2044_, v_a_2045_, v_as_2046_, v_i_boxed_2054_, v_stop_boxed_2055_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec(v___y_2050_);
lean_dec_ref(v___y_2049_);
lean_dec_ref(v_as_2046_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0(lean_object* v_b_2057_, lean_object* v_a_2058_, uint8_t v_____do__lift_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_){
_start:
{
if (v_____do__lift_2059_ == 0)
{
lean_object* v___x_2065_; lean_object* v___x_2066_; uint8_t v_tag_2067_; 
v___x_2065_ = lean_array_push(v_b_2057_, v_a_2058_);
v___x_2066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
v_tag_2067_ = 0;
struct lean_results_1 _res = {v___x_2066_, v_tag_2067_};
return _res;
}
else
{
lean_object* v___x_2068_; uint8_t v_tag_2069_; 
lean_dec(v_a_2058_);
v___x_2068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2068_, 0, v_b_2057_);
v_tag_2069_ = 0;
struct lean_results_1 _res = {v___x_2068_, v_tag_2069_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_b_2070_, lean_object* v_a_2071_, lean_object* v_____do__lift_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
uint8_t v_____do__lift_930__boxed_2078_; lean_object* v_res_2079_; 
v_____do__lift_930__boxed_2078_ = lean_unbox(v_____do__lift_2072_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0(v_b_2070_, v_a_2071_, v_____do__lift_930__boxed_2078_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_);
v_res_2079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2079_, 0, _res.v0);
}
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
return v_res_2079_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg(lean_object* v_eq_2080_, lean_object* v_as_2081_, size_t v_sz_2082_, size_t v_i_2083_, lean_object* v_b_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_){
_start:
{
lean_object* v___y_2091_; uint8_t v___x_2102_; 
v___x_2102_ = lean_usize_dec_lt(v_i_2083_, v_sz_2082_);
if (v___x_2102_ == 0)
{
uint8_t v_tag_2103_; 
lean_dec_ref(v_eq_2080_);
v_tag_2103_ = 0;
struct lean_results_1 _res = {v_b_2084_, v_tag_2103_};
return _res;
}
else
{
lean_object* v___x_2104_; lean_object* v_a_2105_; lean_object* v___x_2106_; uint8_t v___x_2107_; 
v___x_2104_ = lean_unsigned_to_nat(0u);
v_a_2105_ = lean_array_uget_borrowed(v_as_2081_, v_i_2083_);
v___x_2106_ = lean_array_get_size(v_b_2084_);
v___x_2107_ = lean_nat_dec_lt(v___x_2104_, v___x_2106_);
if (v___x_2107_ == 0)
{
lean_object* v___x_2108_; 
lean_inc(v_a_2105_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0(v_b_2084_, v_a_2105_, v___x_2107_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
v___x_2108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2108_, 0, _res.v0);
}
v___y_2091_ = v___x_2108_;
goto v___jp_2090_;
}
else
{
size_t v___x_2109_; size_t v___x_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; 
v___x_2109_ = ((size_t)0ULL);
v___x_2110_ = lean_usize_of_nat(v___x_2106_);
lean_inc(v_a_2105_);
lean_inc_ref(v_eq_2080_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg(v_eq_2080_, v_a_2105_, v_b_2084_, v___x_2109_, v___x_2110_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
if (v___y_2112_ == 0)
{
uint8_t v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = lean_unbox(v___y_2111_);
lean_dec(v___y_2111_);
lean_inc(v_a_2105_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___lam__0(v_b_2084_, v_a_2105_, v___x_2113_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
v___x_2114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2114_, 0, _res.v0);
}
v___y_2091_ = v___x_2114_;
goto v___jp_2090_;
}
else
{
uint8_t v_tag_2115_; 
lean_dec_ref(v_b_2084_);
lean_dec_ref(v_eq_2080_);
v_tag_2115_ = 1;
struct lean_results_1 _res = {v___y_2111_, v_tag_2115_};
return _res;
}
}
}
v___jp_2090_:
{
if (lean_ptr_tag(v___y_2091_) == 0)
{
lean_object* v_a_2092_; 
v_a_2092_ = lean_ctor_get(v___y_2091_, 0);
lean_inc(v_a_2092_);
lean_dec_ref_known(v___y_2091_, 1);
if (lean_obj_tag(v_a_2092_) == 0)
{
lean_object* v_a_2093_; uint8_t v_tag_2094_; 
lean_dec_ref(v_eq_2080_);
v_a_2093_ = lean_ctor_get(v_a_2092_, 0);
lean_inc(v_a_2093_);
lean_dec_ref_known(v_a_2092_, 1);
v_tag_2094_ = 0;
struct lean_results_1 _res = {v_a_2093_, v_tag_2094_};
return _res;
}
else
{
lean_object* v_a_2095_; size_t v___x_2096_; size_t v___x_2097_; 
v_a_2095_ = lean_ctor_get(v_a_2092_, 0);
lean_inc(v_a_2095_);
lean_dec_ref_known(v_a_2092_, 1);
v___x_2096_ = ((size_t)1ULL);
v___x_2097_ = lean_usize_add(v_i_2083_, v___x_2096_);
v_i_2083_ = v___x_2097_;
v_b_2084_ = v_a_2095_;
goto _start;
}
}
else
{
lean_object* v_a_2100_; uint8_t v_tag_2101_; 
lean_dec_ref(v_eq_2080_);
v_a_2100_ = lean_ctor_get(v___y_2091_, 0);
lean_inc(v_a_2100_);
lean_dec_ref_known(v___y_2091_, 1);
v_tag_2101_ = 1;
struct lean_results_1 _res = {v_a_2100_, v_tag_2101_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg___boxed(lean_object* v_eq_2116_, lean_object* v_as_2117_, lean_object* v_sz_2118_, lean_object* v_i_2119_, lean_object* v_b_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_){
_start:
{
size_t v_sz_boxed_2126_; size_t v_i_boxed_2127_; lean_object* v_res_2128_; 
v_sz_boxed_2126_ = lean_unbox_usize(v_sz_2118_);
lean_dec(v_sz_2118_);
v_i_boxed_2127_ = lean_unbox_usize(v_i_2119_);
lean_dec(v_i_2119_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg(v_eq_2116_, v_as_2117_, v_sz_boxed_2126_, v_i_boxed_2127_, v_b_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_);
v_res_2128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2128_, 0, _res.v0);
}
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v___y_2122_);
lean_dec_ref(v___y_2121_);
lean_dec_ref(v_as_2117_);
return v_res_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg(lean_object* v_eq_2129_, lean_object* v_xs_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_){
_start:
{
lean_object* v_ret_2136_; size_t v_sz_2137_; size_t v___x_2138_; 
v_ret_2136_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___closed__0));
v_sz_2137_ = lean_array_size(v_xs_2130_);
v___x_2138_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg(v_eq_2129_, v_xs_2130_, v_sz_2137_, v___x_2138_, v_ret_2136_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg___boxed(lean_object* v_eq_2141_, lean_object* v_xs_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v_res_2148_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg(v_eq_2141_, v_xs_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_);
v_res_2148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2148_, 0, _res.v0);
}
lean_dec(v___y_2146_);
lean_dec_ref(v___y_2145_);
lean_dec(v___y_2144_);
lean_dec_ref(v___y_2143_);
lean_dec_ref(v_xs_2142_);
return v_res_2148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_inductiveGroups(lean_object* v_recArgInfos_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
lean_object* v___x_2156_; size_t v_sz_2157_; size_t v___x_2158_; lean_object* v___x_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; 
v___x_2156_ = ((lean_object*)(l_Lean_Elab_Structural_inductiveGroups___closed__0));
v_sz_2157_ = lean_array_size(v_recArgInfos_2150_);
v___x_2158_ = ((size_t)0ULL);
v___x_2159_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_inductiveGroups_spec__0(v_sz_2157_, v___x_2158_, v_recArgInfos_2150_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg(v___x_2156_, v___x_2159_, v_a_2151_, v_a_2152_, v_a_2153_, v_a_2154_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
lean_dec_ref(v___x_2159_);
struct lean_results_1 _res = {v___y_2160_, v___y_2161_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inductiveGroups___boxed(lean_object* v_recArgInfos_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_){
_start:
{
lean_object* v_res_2168_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_inductiveGroups(v_recArgInfos_2162_, v_a_2163_, v_a_2164_, v_a_2165_, v_a_2166_);
v_res_2168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2168_, 0, _res.v0);
}
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
lean_dec(v_a_2164_);
lean_dec_ref(v_a_2163_);
return v_res_2168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1(lean_object* v_00_u03b1_2169_, lean_object* v_eq_2170_, lean_object* v_xs_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
return l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___redArg(v_eq_2170_, v_xs_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1___boxed(lean_object* v_00_u03b1_2179_, lean_object* v_eq_2180_, lean_object* v_xs_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_){
_start:
{
lean_object* v_res_2187_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1(v_00_u03b1_2179_, v_eq_2180_, v_xs_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_);
v_res_2187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2187_, 0, _res.v0);
}
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
lean_dec_ref(v_xs_2181_);
return v_res_2187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1(lean_object* v_00_u03b1_2188_, lean_object* v_eq_2189_, lean_object* v_a_2190_, lean_object* v_as_2191_, size_t v_i_2192_, size_t v_stop_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___redArg(v_eq_2189_, v_a_2190_, v_as_2191_, v_i_2192_, v_stop_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2201_, lean_object* v_eq_2202_, lean_object* v_a_2203_, lean_object* v_as_2204_, lean_object* v_i_2205_, lean_object* v_stop_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_){
_start:
{
size_t v_i_boxed_2212_; size_t v_stop_boxed_2213_; lean_object* v_res_2214_; 
v_i_boxed_2212_ = lean_unbox_usize(v_i_2205_);
lean_dec(v_i_2205_);
v_stop_boxed_2213_ = lean_unbox_usize(v_stop_2206_);
lean_dec(v_stop_2206_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__1(v_00_u03b1_2201_, v_eq_2202_, v_a_2203_, v_as_2204_, v_i_boxed_2212_, v_stop_boxed_2213_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_);
v_res_2214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2214_, 0, _res.v0);
}
lean_dec(v___y_2210_);
lean_dec_ref(v___y_2209_);
lean_dec(v___y_2208_);
lean_dec_ref(v___y_2207_);
lean_dec_ref(v_as_2204_);
return v_res_2214_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2(lean_object* v_00_u03b1_2215_, lean_object* v_eq_2216_, lean_object* v_as_2217_, size_t v_sz_2218_, size_t v_i_2219_, lean_object* v_b_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___redArg(v_eq_2216_, v_as_2217_, v_sz_2218_, v_i_2219_, v_b_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2228_, lean_object* v_eq_2229_, lean_object* v_as_2230_, lean_object* v_sz_2231_, lean_object* v_i_2232_, lean_object* v_b_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
size_t v_sz_boxed_2239_; size_t v_i_boxed_2240_; lean_object* v_res_2241_; 
v_sz_boxed_2239_ = lean_unbox_usize(v_sz_2231_);
lean_dec(v_sz_2231_);
v_i_boxed_2240_ = lean_unbox_usize(v_i_2232_);
lean_dec(v_i_2232_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___at___00Lean_Elab_Structural_inductiveGroups_spec__1_spec__2(v_00_u03b1_2228_, v_eq_2229_, v_as_2230_, v_sz_boxed_2239_, v_i_boxed_2240_, v_b_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_);
v_res_2241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2241_, 0, _res.v0);
}
lean_dec(v___y_2237_);
lean_dec_ref(v___y_2236_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec_ref(v_as_2230_);
return v_res_2241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg(lean_object* v_e_2242_, lean_object* v___y_2243_){
_start:
{
uint8_t v___x_2245_; 
v___x_2245_ = l_Lean_Expr_hasMVar(v_e_2242_);
if (v___x_2245_ == 0)
{
uint8_t v_tag_2246_; 
v_tag_2246_ = 0;
struct lean_results_1 _res = {v_e_2242_, v_tag_2246_};
return _res;
}
else
{
lean_object* v___x_2247_; lean_object* v_mctx_2248_; lean_object* v___x_2249_; lean_object* v_fst_2250_; lean_object* v_snd_2251_; lean_object* v___x_2252_; lean_object* v_cache_2253_; lean_object* v_zetaDeltaFVarIds_2254_; lean_object* v_postponed_2255_; lean_object* v_diag_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2265_; 
v___x_2247_ = lean_st_ref_get(v___y_2243_);
v_mctx_2248_ = lean_ctor_get(v___x_2247_, 0);
lean_inc_ref(v_mctx_2248_);
lean_dec(v___x_2247_);
v___x_2249_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2242_, v_mctx_2248_);
v_fst_2250_ = lean_ctor_get(v___x_2249_, 0);
lean_inc(v_fst_2250_);
v_snd_2251_ = lean_ctor_get(v___x_2249_, 1);
lean_inc(v_snd_2251_);
lean_dec_ref(v___x_2249_);
v___x_2252_ = lean_st_ref_take(v___y_2243_);
v_cache_2253_ = lean_ctor_get(v___x_2252_, 1);
v_zetaDeltaFVarIds_2254_ = lean_ctor_get(v___x_2252_, 2);
v_postponed_2255_ = lean_ctor_get(v___x_2252_, 3);
v_diag_2256_ = lean_ctor_get(v___x_2252_, 4);
v_isSharedCheck_2265_ = !lean_is_exclusive(v___x_2252_);
if (v_isSharedCheck_2265_ == 0)
{
lean_object* v_unused_2266_; 
v_unused_2266_ = lean_ctor_get(v___x_2252_, 0);
lean_dec(v_unused_2266_);
v___x_2258_ = v___x_2252_;
v_isShared_2259_ = v_isSharedCheck_2265_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_diag_2256_);
lean_inc(v_postponed_2255_);
lean_inc(v_zetaDeltaFVarIds_2254_);
lean_inc(v_cache_2253_);
lean_dec(v___x_2252_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2265_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
if (v_isShared_2259_ == 0)
{
lean_ctor_set(v___x_2258_, 0, v_snd_2251_);
v___x_2261_ = v___x_2258_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_snd_2251_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_cache_2253_);
lean_ctor_set(v_reuseFailAlloc_2264_, 2, v_zetaDeltaFVarIds_2254_);
lean_ctor_set(v_reuseFailAlloc_2264_, 3, v_postponed_2255_);
lean_ctor_set(v_reuseFailAlloc_2264_, 4, v_diag_2256_);
v___x_2261_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2262_; uint8_t v_tag_2263_; 
v___x_2262_ = lean_st_ref_put(v___y_2243_, v___x_2261_);
v_tag_2263_ = 0;
struct lean_results_1 _res = {v_fst_2250_, v_tag_2263_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg___boxed(lean_object* v_e_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
lean_object* v_res_2270_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg(v_e_2267_, v___y_2268_);
v_res_2270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2270_, 0, _res.v0);
}
lean_dec(v___y_2268_);
return v_res_2270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0(lean_object* v_e_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg(v_e_2271_, v___y_2273_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___boxed(lean_object* v_e_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v_res_2285_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0(v_e_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_);
v_res_2285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2285_, 0, _res.v0);
}
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
return v_res_2285_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2287_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__2));
v___x_2288_ = lean_unsigned_to_nat(109u);
v___x_2289_ = lean_unsigned_to_nat(216u);
v___x_2290_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__0));
v___x_2291_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_getRecArgInfo_spec__5___closed__0));
v___x_2292_ = l_mkPanicMessageWithDecl(v___x_2291_, v___x_2290_, v___x_2289_, v___x_2288_, v___x_2287_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2(lean_object* v___x_2293_, size_t v_sz_2294_, size_t v_i_2295_, lean_object* v_bs_2296_){
_start:
{
uint8_t v___x_2297_; 
v___x_2297_ = lean_usize_dec_lt(v_i_2295_, v_sz_2294_);
if (v___x_2297_ == 0)
{
return v_bs_2296_;
}
else
{
lean_object* v_v_2298_; lean_object* v___x_2299_; lean_object* v_bs_x27_2300_; lean_object* v___y_2302_; lean_object* v___x_2307_; 
v_v_2298_ = lean_array_uget(v_bs_2296_, v_i_2295_);
v___x_2299_ = lean_unsigned_to_nat(0u);
v_bs_x27_2300_ = lean_array_uset(v_bs_2296_, v_i_2295_, v___x_2299_);
v___x_2307_ = l_Array_idxOf_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_getIndexMinPos_spec__0(v___x_2293_, v_v_2298_);
lean_dec(v_v_2298_);
if (!lean_is_scalar(v___x_2307_))
{
lean_object* v_val_2310_; 
v_val_2310_ = lean_ctor_get(v___x_2307_, 0);
lean_inc(v_val_2310_);
lean_dec_ref_known(v___x_2307_, 1);
v___y_2302_ = v_val_2310_;
goto v___jp_2301_;
}
else
{
lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2308_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___closed__1);
v___x_2309_ = l_panic___at___00Lean_Elab_Structural_getRecArgInfo_spec__1(v___x_2308_);
v___y_2302_ = v___x_2309_;
goto v___jp_2301_;
}
v___jp_2301_:
{
size_t v___x_2303_; size_t v___x_2304_; lean_object* v___x_2305_; 
v___x_2303_ = ((size_t)1ULL);
v___x_2304_ = lean_usize_add(v_i_2295_, v___x_2303_);
v___x_2305_ = lean_array_uset(v_bs_x27_2300_, v_i_2295_, v___y_2302_);
v_i_2295_ = v___x_2304_;
v_bs_2296_ = v___x_2305_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2___boxed(lean_object* v___x_2311_, lean_object* v_sz_2312_, lean_object* v_i_2313_, lean_object* v_bs_2314_){
_start:
{
size_t v_sz_boxed_2315_; size_t v_i_boxed_2316_; lean_object* v_res_2317_; 
v_sz_boxed_2315_ = lean_unbox_usize(v_sz_2312_);
lean_dec(v_sz_2312_);
v_i_boxed_2316_ = lean_unbox_usize(v_i_2313_);
lean_dec(v_i_2313_);
v_res_2317_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2(v___x_2311_, v_sz_boxed_2315_, v_i_boxed_2316_, v_bs_2314_);
lean_dec_ref(v___x_2311_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1(size_t v_sz_2318_, size_t v_i_2319_, lean_object* v_bs_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_){
_start:
{
uint8_t v___x_2326_; 
v___x_2326_ = lean_usize_dec_lt(v_i_2319_, v_sz_2318_);
if (v___x_2326_ == 0)
{
uint8_t v_tag_2327_; 
v_tag_2327_ = 0;
struct lean_results_1 _res = {v_bs_2320_, v_tag_2327_};
return _res;
}
else
{
lean_object* v_v_2328_; lean_object* v___x_2329_; lean_object* v_bs_x27_2330_; lean_object* v___y_2331_; uint8_t v___y_2332_; 
v_v_2328_ = lean_array_uget(v_bs_2320_, v_i_2319_);
v___x_2329_ = lean_unsigned_to_nat(0u);
v_bs_x27_2330_ = lean_array_uset(v_bs_2320_, v_i_2319_, v___x_2329_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Structural_argsInGroup_spec__0___redArg(v_v_2328_, v___y_2322_);
v___y_2331_ = _res.v0;
v___y_2332_ = _res.v1;
}
if (v___y_2332_ == 0)
{
size_t v___x_2333_; size_t v___x_2334_; lean_object* v___x_2335_; 
v___x_2333_ = ((size_t)1ULL);
v___x_2334_ = lean_usize_add(v_i_2319_, v___x_2333_);
v___x_2335_ = lean_array_uset(v_bs_x27_2330_, v_i_2319_, v___y_2331_);
v_i_2319_ = v___x_2334_;
v_bs_2320_ = v___x_2335_;
goto _start;
}
else
{
uint8_t v_tag_2338_; 
lean_dec_ref(v_bs_x27_2330_);
v_tag_2338_ = 1;
struct lean_results_1 _res = {v___y_2331_, v_tag_2338_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1___boxed(lean_object* v_sz_2339_, lean_object* v_i_2340_, lean_object* v_bs_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_){
_start:
{
size_t v_sz_boxed_2347_; size_t v_i_boxed_2348_; lean_object* v_res_2349_; 
v_sz_boxed_2347_ = lean_unbox_usize(v_sz_2339_);
lean_dec(v_sz_2339_);
v_i_boxed_2348_ = lean_unbox_usize(v_i_2340_);
lean_dec(v_i_2340_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1(v_sz_boxed_2347_, v_i_boxed_2348_, v_bs_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_);
v_res_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2349_, 0, _res.v0);
}
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
return v_res_2349_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3(uint8_t v_a_2350_, lean_object* v___x_2351_, lean_object* v_as_2352_, size_t v_i_2353_, size_t v_stop_2354_){
_start:
{
uint8_t v___x_2355_; 
v___x_2355_ = lean_usize_dec_eq(v_i_2353_, v_stop_2354_);
if (v___x_2355_ == 0)
{
uint8_t v___x_2356_; uint8_t v___y_2358_; lean_object* v___x_2362_; uint8_t v___x_2363_; 
v___x_2356_ = 1;
v___x_2362_ = lean_array_uget_borrowed(v_as_2352_, v_i_2353_);
v___x_2363_ = l_Lean_Expr_isFVar(v___x_2362_);
if (v___x_2363_ == 0)
{
v___y_2358_ = v_a_2350_;
goto v___jp_2357_;
}
else
{
lean_object* v___x_2364_; uint8_t v___x_2365_; 
v___x_2364_ = lean_unsigned_to_nat(0u);
v___x_2365_ = lean_nat_dec_eq(v___x_2351_, v___x_2364_);
v___y_2358_ = v___x_2365_;
goto v___jp_2357_;
}
v___jp_2357_:
{
if (v___y_2358_ == 0)
{
size_t v___x_2359_; size_t v___x_2360_; 
v___x_2359_ = ((size_t)1ULL);
v___x_2360_ = lean_usize_add(v_i_2353_, v___x_2359_);
v_i_2353_ = v___x_2360_;
goto _start;
}
else
{
return v___x_2356_;
}
}
}
else
{
uint8_t v___x_2366_; 
v___x_2366_ = 0;
return v___x_2366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3___boxed(lean_object* v_a_2367_, lean_object* v___x_2368_, lean_object* v_as_2369_, lean_object* v_i_2370_, lean_object* v_stop_2371_){
_start:
{
uint8_t v_a_6428__boxed_2372_; size_t v_i_boxed_2373_; size_t v_stop_boxed_2374_; uint8_t v_res_2375_; lean_object* v_r_2376_; 
v_a_6428__boxed_2372_ = lean_unbox(v_a_2367_);
v_i_boxed_2373_ = lean_unbox_usize(v_i_2370_);
lean_dec(v_i_2370_);
v_stop_boxed_2374_ = lean_unbox_usize(v_stop_2371_);
lean_dec(v_stop_2371_);
v_res_2375_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3(v_a_6428__boxed_2372_, v___x_2368_, v_as_2369_, v_i_boxed_2373_, v_stop_boxed_2374_);
lean_dec_ref(v_as_2369_);
lean_dec(v___x_2368_);
v_r_2376_ = lean_box(v_res_2375_);
return v_r_2376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4_spec__4(lean_object* v___x_2377_, lean_object* v_ys_2378_, lean_object* v___x_2379_, lean_object* v_recArgInfo_2380_, lean_object* v___x_2381_, lean_object* v___x_2382_, lean_object* v_group_2383_, lean_object* v___x_2384_, lean_object* v_as_2385_, size_t v_sz_2386_, size_t v_i_2387_, lean_object* v_b_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_){
_start:
{
lean_object* v_a_2395_; uint8_t v___x_2400_; 
v___x_2400_ = lean_usize_dec_lt(v_i_2387_, v_sz_2386_);
if (v___x_2400_ == 0)
{
uint8_t v_tag_2401_; 
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_tag_2401_ = 0;
struct lean_results_1 _res = {v_b_2388_, v_tag_2401_};
return _res;
}
else
{
lean_object* v_snd_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2517_; 
v_snd_2402_ = lean_ctor_get(v_b_2388_, 1);
v_isSharedCheck_2517_ = !lean_is_exclusive(v_b_2388_);
if (v_isSharedCheck_2517_ == 0)
{
lean_object* v_unused_2518_; 
v_unused_2518_ = lean_ctor_get(v_b_2388_, 0);
lean_dec(v_unused_2518_);
v___x_2404_ = v_b_2388_;
v_isShared_2405_ = v_isSharedCheck_2517_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_snd_2402_);
lean_dec(v_b_2388_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2517_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v_next_2406_; lean_object* v_upperBound_2407_; lean_object* v___x_2408_; 
v_next_2406_ = lean_ctor_get(v_snd_2402_, 0);
lean_inc(v_next_2406_);
v_upperBound_2407_ = lean_ctor_get(v_snd_2402_, 1);
v___x_2408_ = lean_box(0);
if (!lean_is_scalar(v_next_2406_))
{
lean_object* v_val_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2516_; 
v_val_2414_ = lean_ctor_get(v_next_2406_, 0);
v_isSharedCheck_2516_ = !lean_is_exclusive(v_next_2406_);
if (v_isSharedCheck_2516_ == 0)
{
v___x_2416_ = v_next_2406_;
v_isShared_2417_ = v_isSharedCheck_2516_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_val_2414_);
lean_dec(v_next_2406_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2516_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
uint8_t v___x_2418_; 
v___x_2418_ = lean_nat_dec_lt(v_val_2414_, v_upperBound_2407_);
if (v___x_2418_ == 0)
{
lean_del_object(v___x_2416_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
goto v___jp_2409_;
}
else
{
lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2513_; 
lean_inc(v_upperBound_2407_);
lean_del_object(v___x_2404_);
v_isSharedCheck_2513_ = !lean_is_exclusive(v_snd_2402_);
if (v_isSharedCheck_2513_ == 0)
{
lean_object* v_unused_2514_; lean_object* v_unused_2515_; 
v_unused_2514_ = lean_ctor_get(v_snd_2402_, 1);
lean_dec(v_unused_2514_);
v_unused_2515_ = lean_ctor_get(v_snd_2402_, 0);
lean_dec(v_unused_2515_);
v___x_2420_ = v_snd_2402_;
v_isShared_2421_ = v_isSharedCheck_2513_;
goto v_resetjp_2419_;
}
else
{
lean_dec(v_snd_2402_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2513_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v_a_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2426_; 
v_a_2422_ = lean_array_uget_borrowed(v_as_2385_, v_i_2387_);
v___x_2423_ = lean_unsigned_to_nat(1u);
v___x_2424_ = lean_nat_add(v_val_2414_, v___x_2423_);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 0, v___x_2424_);
v___x_2426_ = v___x_2416_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v___x_2424_);
v___x_2426_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
lean_object* v___x_2428_; 
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 0, v___x_2426_);
v___x_2428_ = v___x_2420_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v_upperBound_2407_);
v___x_2428_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
lean_object* v___x_2429_; 
lean_inc_ref(v___x_2377_);
v___x_2429_ = lean_infer_type(v___x_2377_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
if (lean_ptr_tag(v___x_2429_) == 0)
{
lean_object* v_a_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2508_; 
v_a_2430_ = lean_ctor_get(v___x_2429_, 0);
v_isSharedCheck_2508_ = !lean_is_exclusive(v___x_2429_);
if (v_isSharedCheck_2508_ == 0)
{
v___x_2432_ = v___x_2429_;
v_isShared_2433_ = v_isSharedCheck_2508_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_a_2430_);
lean_dec(v___x_2429_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2508_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v___y_2434_; uint8_t v___y_2435_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_2430_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
if (v___y_2435_ == 0)
{
uint8_t v___x_2436_; lean_object* v___y_2437_; uint8_t v___y_2438_; 
v___x_2436_ = 0;
lean_inc(v_a_2422_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_2422_, v___x_2436_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v___y_2437_ = _res.v0;
v___y_2438_ = _res.v1;
}
if (v___y_2438_ == 0)
{
lean_object* v_snd_2439_; lean_object* v_fst_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2505_; 
v_snd_2439_ = lean_ctor_get(v___y_2437_, 1);
v_fst_2440_ = lean_ctor_get(v___y_2437_, 0);
v_isSharedCheck_2505_ = !lean_is_exclusive(v___y_2437_);
if (v_isSharedCheck_2505_ == 0)
{
v___x_2442_ = v___y_2437_;
v_isShared_2443_ = v_isSharedCheck_2505_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_snd_2439_);
lean_inc(v_fst_2440_);
lean_dec(v___y_2437_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2505_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v_snd_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2503_; 
v_snd_2444_ = lean_ctor_get(v_snd_2439_, 1);
v_isSharedCheck_2503_ = !lean_is_exclusive(v_snd_2439_);
if (v_isSharedCheck_2503_ == 0)
{
lean_object* v_unused_2504_; 
v_unused_2504_ = lean_ctor_get(v_snd_2439_, 0);
lean_dec(v_unused_2504_);
v___x_2446_ = v_snd_2439_;
v_isShared_2447_ = v_isSharedCheck_2503_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_snd_2444_);
lean_dec(v_snd_2439_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2503_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___y_2448_; uint8_t v___y_2449_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_snd_2444_, v___y_2434_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v___y_2448_ = _res.v0;
v___y_2449_ = _res.v1;
}
if (v___y_2449_ == 0)
{
uint8_t v___x_2450_; 
v___x_2450_ = lean_unbox(v___y_2448_);
if (v___x_2450_ == 0)
{
lean_object* v___x_2452_; 
lean_dec(v___y_2448_);
lean_del_object(v___x_2442_);
lean_dec(v_fst_2440_);
lean_del_object(v___x_2432_);
lean_dec(v_val_2414_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2428_);
lean_ctor_set(v___x_2446_, 0, v___x_2408_);
v___x_2452_ = v___x_2446_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v___x_2428_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
v_a_2395_ = v___x_2452_;
goto v___jp_2394_;
}
}
else
{
size_t v_sz_2454_; size_t v___x_2455_; lean_object* v___y_2456_; uint8_t v___y_2457_; 
v_sz_2454_ = lean_array_size(v_fst_2440_);
v___x_2455_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1(v_sz_2454_, v___x_2455_, v_fst_2440_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v___y_2456_ = _res.v0;
v___y_2457_ = _res.v1;
}
if (v___y_2457_ == 0)
{
lean_object* v___x_2492_; lean_object* v___x_2493_; uint8_t v___x_2494_; 
v___x_2492_ = lean_unsigned_to_nat(0u);
v___x_2493_ = lean_array_get_size(v___y_2456_);
v___x_2494_ = lean_nat_dec_lt(v___x_2492_, v___x_2493_);
if (v___x_2494_ == 0)
{
lean_dec(v___y_2448_);
lean_del_object(v___x_2442_);
goto v___jp_2458_;
}
else
{
if (v___x_2494_ == 0)
{
lean_dec(v___y_2448_);
lean_del_object(v___x_2442_);
goto v___jp_2458_;
}
else
{
size_t v___x_2495_; uint8_t v___x_2496_; uint8_t v___x_2497_; 
v___x_2495_ = lean_usize_of_nat(v___x_2493_);
v___x_2496_ = lean_unbox(v___y_2448_);
lean_dec(v___y_2448_);
v___x_2497_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3(v___x_2496_, v___x_2384_, v___y_2456_, v___x_2455_, v___x_2495_);
if (v___x_2497_ == 0)
{
lean_del_object(v___x_2442_);
goto v___jp_2458_;
}
else
{
lean_object* v___x_2499_; 
lean_dec(v___y_2456_);
lean_del_object(v___x_2446_);
lean_del_object(v___x_2432_);
lean_dec(v_val_2414_);
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 1, v___x_2428_);
lean_ctor_set(v___x_2442_, 0, v___x_2408_);
v___x_2499_ = v___x_2442_;
goto v_reusejp_2498_;
}
else
{
lean_object* v_reuseFailAlloc_2500_; 
v_reuseFailAlloc_2500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2500_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2500_, 1, v___x_2428_);
v___x_2499_ = v_reuseFailAlloc_2500_;
goto v_reusejp_2498_;
}
v_reusejp_2498_:
{
v_a_2395_ = v___x_2499_;
goto v___jp_2394_;
}
}
}
}
v___jp_2458_:
{
uint8_t v___x_2459_; 
v___x_2459_ = l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3(v___y_2456_);
if (v___x_2459_ == 0)
{
lean_object* v___x_2461_; 
lean_dec(v___y_2456_);
lean_del_object(v___x_2432_);
lean_dec(v_val_2414_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2428_);
lean_ctor_set(v___x_2446_, 0, v___x_2408_);
v___x_2461_ = v___x_2446_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2462_, 1, v___x_2428_);
v___x_2461_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
v_a_2395_ = v___x_2461_;
goto v___jp_2394_;
}
}
else
{
lean_object* v___y_2463_; uint8_t v___y_2464_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f(v_ys_2378_, v___y_2456_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v___y_2463_ = _res.v0;
v___y_2464_ = _res.v1;
}
if (v___y_2464_ == 0)
{
if (lean_obj_tag(v___y_2463_) == 1)
{
lean_object* v___x_2466_; 
lean_dec_ref_known(v___y_2463_, 1);
lean_dec(v___y_2456_);
lean_del_object(v___x_2432_);
lean_dec(v_val_2414_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2428_);
lean_ctor_set(v___x_2446_, 0, v___x_2408_);
v___x_2466_ = v___x_2446_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v___x_2428_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
v_a_2395_ = v___x_2466_;
goto v___jp_2394_;
}
}
else
{
lean_object* v_fnName_2468_; lean_object* v___x_2470_; uint8_t v_isShared_2471_; uint8_t v_isSharedCheck_2485_; 
lean_dec(v___y_2463_);
lean_dec_ref(v___x_2377_);
v_fnName_2468_ = lean_ctor_get(v_recArgInfo_2380_, 0);
v_isSharedCheck_2485_ = !lean_is_exclusive(v_recArgInfo_2380_);
if (v_isSharedCheck_2485_ == 0)
{
lean_object* v_unused_2486_; lean_object* v_unused_2487_; lean_object* v_unused_2488_; lean_object* v_unused_2489_; lean_object* v_unused_2490_; 
v_unused_2486_ = lean_ctor_get(v_recArgInfo_2380_, 5);
lean_dec(v_unused_2486_);
v_unused_2487_ = lean_ctor_get(v_recArgInfo_2380_, 4);
lean_dec(v_unused_2487_);
v_unused_2488_ = lean_ctor_get(v_recArgInfo_2380_, 3);
lean_dec(v_unused_2488_);
v_unused_2489_ = lean_ctor_get(v_recArgInfo_2380_, 2);
lean_dec(v_unused_2489_);
v_unused_2490_ = lean_ctor_get(v_recArgInfo_2380_, 1);
lean_dec(v_unused_2490_);
v___x_2470_ = v_recArgInfo_2380_;
v_isShared_2471_ = v_isSharedCheck_2485_;
goto v_resetjp_2469_;
}
else
{
lean_inc(v_fnName_2468_);
lean_dec(v_recArgInfo_2380_);
v___x_2470_ = lean_box(0);
v_isShared_2471_ = v_isSharedCheck_2485_;
goto v_resetjp_2469_;
}
v_resetjp_2469_:
{
size_t v_sz_2472_; lean_object* v___x_2473_; lean_object* v___x_2475_; 
v_sz_2472_ = lean_array_size(v___y_2456_);
v___x_2473_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2(v___x_2379_, v_sz_2472_, v___x_2455_, v___y_2456_);
if (v_isShared_2471_ == 0)
{
lean_ctor_set(v___x_2470_, 5, v_val_2414_);
lean_ctor_set(v___x_2470_, 4, v_group_2383_);
lean_ctor_set(v___x_2470_, 3, v___x_2473_);
lean_ctor_set(v___x_2470_, 2, v___x_2382_);
lean_ctor_set(v___x_2470_, 1, v___x_2381_);
v___x_2475_ = v___x_2470_;
goto v_reusejp_2474_;
}
else
{
lean_object* v_reuseFailAlloc_2484_; 
v_reuseFailAlloc_2484_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2484_, 0, v_fnName_2468_);
lean_ctor_set(v_reuseFailAlloc_2484_, 1, v___x_2381_);
lean_ctor_set(v_reuseFailAlloc_2484_, 2, v___x_2382_);
lean_ctor_set(v_reuseFailAlloc_2484_, 3, v___x_2473_);
lean_ctor_set(v_reuseFailAlloc_2484_, 4, v_group_2383_);
lean_ctor_set(v_reuseFailAlloc_2484_, 5, v_val_2414_);
v___x_2475_ = v_reuseFailAlloc_2484_;
goto v_reusejp_2474_;
}
v_reusejp_2474_:
{
lean_object* v___x_2477_; 
if (v_isShared_2433_ == 0)
{
lean_ctor_set_tag(v___x_2432_, 1);
lean_ctor_set(v___x_2432_, 0, v___x_2475_);
v___x_2477_ = v___x_2432_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v___x_2475_);
v___x_2477_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
lean_object* v___x_2478_; lean_object* v___x_2480_; 
v___x_2478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2428_);
lean_ctor_set(v___x_2446_, 0, v___x_2478_);
v___x_2480_ = v___x_2446_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v___x_2478_);
lean_ctor_set(v_reuseFailAlloc_2482_, 1, v___x_2428_);
v___x_2480_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
uint8_t v_tag_2481_; 
v_tag_2481_ = 0;
struct lean_results_1 _res = {v___x_2480_, v_tag_2481_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2491_; 
lean_dec(v___y_2456_);
lean_del_object(v___x_2446_);
lean_del_object(v___x_2432_);
lean_dec_ref(v___x_2428_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2463_, v_tag_2491_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2501_; 
lean_dec(v___y_2448_);
lean_del_object(v___x_2446_);
lean_del_object(v___x_2442_);
lean_del_object(v___x_2432_);
lean_dec_ref(v___x_2428_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_tag_2501_ = 1;
struct lean_results_1 _res = {v___y_2456_, v_tag_2501_};
return _res;
}
}
}
else
{
uint8_t v_tag_2502_; 
lean_del_object(v___x_2446_);
lean_del_object(v___x_2442_);
lean_dec(v_fst_2440_);
lean_del_object(v___x_2432_);
lean_dec_ref(v___x_2428_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_tag_2502_ = 1;
struct lean_results_1 _res = {v___y_2448_, v_tag_2502_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2506_; 
lean_dec(v___y_2434_);
lean_del_object(v___x_2432_);
lean_dec_ref(v___x_2428_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_tag_2506_ = 1;
struct lean_results_1 _res = {v___y_2437_, v_tag_2506_};
return _res;
}
}
else
{
uint8_t v_tag_2507_; 
lean_del_object(v___x_2432_);
lean_dec_ref(v___x_2428_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_tag_2507_ = 1;
struct lean_results_1 _res = {v___y_2434_, v_tag_2507_};
return _res;
}
}
}
else
{
lean_object* v_a_2509_; uint8_t v_tag_2510_; 
lean_dec_ref(v___x_2428_);
lean_dec(v_val_2414_);
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
v_a_2509_ = lean_ctor_get(v___x_2429_, 0);
lean_inc(v_a_2509_);
lean_dec_ref_known(v___x_2429_, 1);
v_tag_2510_ = 1;
struct lean_results_1 _res = {v_a_2509_, v_tag_2510_};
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
lean_dec_ref(v_group_2383_);
lean_dec(v___x_2382_);
lean_dec_ref(v___x_2381_);
lean_dec_ref(v_recArgInfo_2380_);
lean_dec_ref(v___x_2377_);
goto v___jp_2409_;
}
v___jp_2409_:
{
lean_object* v___x_2411_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 0, v___x_2408_);
v___x_2411_ = v___x_2404_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v_snd_2402_);
v___x_2411_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
uint8_t v_tag_2412_; 
v_tag_2412_ = 0;
struct lean_results_1 _res = {v___x_2411_, v_tag_2412_};
return _res;
}
}
}
}
v___jp_2394_:
{
size_t v___x_2396_; size_t v___x_2397_; 
v___x_2396_ = ((size_t)1ULL);
v___x_2397_ = lean_usize_add(v_i_2387_, v___x_2396_);
v_i_2387_ = v___x_2397_;
v_b_2388_ = v_a_2395_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4_spec__4___boxed(lean_object** _args){
lean_object* v___x_2519_ = _args[0];
lean_object* v_ys_2520_ = _args[1];
lean_object* v___x_2521_ = _args[2];
lean_object* v_recArgInfo_2522_ = _args[3];
lean_object* v___x_2523_ = _args[4];
lean_object* v___x_2524_ = _args[5];
lean_object* v_group_2525_ = _args[6];
lean_object* v___x_2526_ = _args[7];
lean_object* v_as_2527_ = _args[8];
lean_object* v_sz_2528_ = _args[9];
lean_object* v_i_2529_ = _args[10];
lean_object* v_b_2530_ = _args[11];
lean_object* v___y_2531_ = _args[12];
lean_object* v___y_2532_ = _args[13];
lean_object* v___y_2533_ = _args[14];
lean_object* v___y_2534_ = _args[15];
lean_object* v___y_2535_ = _args[16];
_start:
{
size_t v_sz_boxed_2536_; size_t v_i_boxed_2537_; lean_object* v_res_2538_; 
v_sz_boxed_2536_ = lean_unbox_usize(v_sz_2528_);
lean_dec(v_sz_2528_);
v_i_boxed_2537_ = lean_unbox_usize(v_i_2529_);
lean_dec(v_i_2529_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4_spec__4(v___x_2519_, v_ys_2520_, v___x_2521_, v_recArgInfo_2522_, v___x_2523_, v___x_2524_, v_group_2525_, v___x_2526_, v_as_2527_, v_sz_boxed_2536_, v_i_boxed_2537_, v_b_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_);
v_res_2538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2538_, 0, _res.v0);
}
lean_dec(v___y_2534_);
lean_dec_ref(v___y_2533_);
lean_dec(v___y_2532_);
lean_dec_ref(v___y_2531_);
lean_dec_ref(v_as_2527_);
lean_dec(v___x_2526_);
lean_dec_ref(v___x_2521_);
lean_dec_ref(v_ys_2520_);
return v_res_2538_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4(lean_object* v___x_2539_, lean_object* v___x_2540_, lean_object* v_ys_2541_, lean_object* v___x_2542_, lean_object* v_recArgInfo_2543_, lean_object* v___x_2544_, lean_object* v___x_2545_, lean_object* v_group_2546_, lean_object* v_as_2547_, size_t v_sz_2548_, size_t v_i_2549_, lean_object* v_b_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_){
_start:
{
lean_object* v_a_2557_; uint8_t v___x_2562_; 
v___x_2562_ = lean_usize_dec_lt(v_i_2549_, v_sz_2548_);
if (v___x_2562_ == 0)
{
uint8_t v_tag_2563_; 
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_tag_2563_ = 0;
struct lean_results_1 _res = {v_b_2550_, v_tag_2563_};
return _res;
}
else
{
lean_object* v_snd_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2679_; 
v_snd_2564_ = lean_ctor_get(v_b_2550_, 1);
v_isSharedCheck_2679_ = !lean_is_exclusive(v_b_2550_);
if (v_isSharedCheck_2679_ == 0)
{
lean_object* v_unused_2680_; 
v_unused_2680_ = lean_ctor_get(v_b_2550_, 0);
lean_dec(v_unused_2680_);
v___x_2566_ = v_b_2550_;
v_isShared_2567_ = v_isSharedCheck_2679_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_snd_2564_);
lean_dec(v_b_2550_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2679_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v_next_2568_; lean_object* v_upperBound_2569_; lean_object* v___x_2570_; 
v_next_2568_ = lean_ctor_get(v_snd_2564_, 0);
lean_inc(v_next_2568_);
v_upperBound_2569_ = lean_ctor_get(v_snd_2564_, 1);
v___x_2570_ = lean_box(0);
if (!lean_is_scalar(v_next_2568_))
{
lean_object* v_val_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2678_; 
v_val_2576_ = lean_ctor_get(v_next_2568_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v_next_2568_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2578_ = v_next_2568_;
v_isShared_2579_ = v_isSharedCheck_2678_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_val_2576_);
lean_dec(v_next_2568_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2678_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
uint8_t v___x_2580_; 
v___x_2580_ = lean_nat_dec_lt(v_val_2576_, v_upperBound_2569_);
if (v___x_2580_ == 0)
{
lean_del_object(v___x_2578_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
goto v___jp_2571_;
}
else
{
lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2675_; 
lean_inc(v_upperBound_2569_);
lean_del_object(v___x_2566_);
v_isSharedCheck_2675_ = !lean_is_exclusive(v_snd_2564_);
if (v_isSharedCheck_2675_ == 0)
{
lean_object* v_unused_2676_; lean_object* v_unused_2677_; 
v_unused_2676_ = lean_ctor_get(v_snd_2564_, 1);
lean_dec(v_unused_2676_);
v_unused_2677_ = lean_ctor_get(v_snd_2564_, 0);
lean_dec(v_unused_2677_);
v___x_2582_ = v_snd_2564_;
v_isShared_2583_ = v_isSharedCheck_2675_;
goto v_resetjp_2581_;
}
else
{
lean_dec(v_snd_2564_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2675_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v_a_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2588_; 
v_a_2584_ = lean_array_uget_borrowed(v_as_2547_, v_i_2549_);
v___x_2585_ = lean_unsigned_to_nat(1u);
v___x_2586_ = lean_nat_add(v_val_2576_, v___x_2585_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 0, v___x_2586_);
v___x_2588_ = v___x_2578_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v___x_2586_);
v___x_2588_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
lean_object* v___x_2590_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 0, v___x_2588_);
v___x_2590_ = v___x_2582_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2588_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v_upperBound_2569_);
v___x_2590_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
lean_object* v___x_2591_; 
lean_inc_ref(v___x_2539_);
v___x_2591_ = lean_infer_type(v___x_2539_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
if (lean_ptr_tag(v___x_2591_) == 0)
{
lean_object* v_a_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2670_; 
v_a_2592_ = lean_ctor_get(v___x_2591_, 0);
v_isSharedCheck_2670_ = !lean_is_exclusive(v___x_2591_);
if (v_isSharedCheck_2670_ == 0)
{
v___x_2594_ = v___x_2591_;
v_isShared_2595_ = v_isSharedCheck_2670_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_a_2592_);
lean_dec(v___x_2591_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2670_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___y_2596_; uint8_t v___y_2597_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_2592_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
if (v___y_2597_ == 0)
{
uint8_t v___x_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v___x_2598_ = 0;
lean_inc(v_a_2584_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_2584_, v___x_2598_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
lean_object* v_snd_2601_; lean_object* v_fst_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2667_; 
v_snd_2601_ = lean_ctor_get(v___y_2599_, 1);
v_fst_2602_ = lean_ctor_get(v___y_2599_, 0);
v_isSharedCheck_2667_ = !lean_is_exclusive(v___y_2599_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2604_ = v___y_2599_;
v_isShared_2605_ = v_isSharedCheck_2667_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_snd_2601_);
lean_inc(v_fst_2602_);
lean_dec(v___y_2599_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2667_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v_snd_2606_; lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2665_; 
v_snd_2606_ = lean_ctor_get(v_snd_2601_, 1);
v_isSharedCheck_2665_ = !lean_is_exclusive(v_snd_2601_);
if (v_isSharedCheck_2665_ == 0)
{
lean_object* v_unused_2666_; 
v_unused_2666_ = lean_ctor_get(v_snd_2601_, 0);
lean_dec(v_unused_2666_);
v___x_2608_ = v_snd_2601_;
v_isShared_2609_ = v_isSharedCheck_2665_;
goto v_resetjp_2607_;
}
else
{
lean_inc(v_snd_2606_);
lean_dec(v_snd_2601_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2665_;
goto v_resetjp_2607_;
}
v_resetjp_2607_:
{
lean_object* v___y_2610_; uint8_t v___y_2611_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_snd_2606_, v___y_2596_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v___y_2610_ = _res.v0;
v___y_2611_ = _res.v1;
}
if (v___y_2611_ == 0)
{
uint8_t v___x_2612_; 
v___x_2612_ = lean_unbox(v___y_2610_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2614_; 
lean_dec(v___y_2610_);
lean_del_object(v___x_2604_);
lean_dec(v_fst_2602_);
lean_del_object(v___x_2594_);
lean_dec(v_val_2576_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 1, v___x_2590_);
lean_ctor_set(v___x_2608_, 0, v___x_2570_);
v___x_2614_ = v___x_2608_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v___x_2570_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v___x_2590_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
v_a_2557_ = v___x_2614_;
goto v___jp_2556_;
}
}
else
{
size_t v_sz_2616_; size_t v___x_2617_; lean_object* v___y_2618_; uint8_t v___y_2619_; 
v_sz_2616_ = lean_array_size(v_fst_2602_);
v___x_2617_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__1(v_sz_2616_, v___x_2617_, v_fst_2602_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v___y_2618_ = _res.v0;
v___y_2619_ = _res.v1;
}
if (v___y_2619_ == 0)
{
lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v___x_2654_ = lean_unsigned_to_nat(0u);
v___x_2655_ = lean_array_get_size(v___y_2618_);
v___x_2656_ = lean_nat_dec_lt(v___x_2654_, v___x_2655_);
if (v___x_2656_ == 0)
{
lean_dec(v___y_2610_);
lean_del_object(v___x_2604_);
goto v___jp_2620_;
}
else
{
if (v___x_2656_ == 0)
{
lean_dec(v___y_2610_);
lean_del_object(v___x_2604_);
goto v___jp_2620_;
}
else
{
size_t v___x_2657_; uint8_t v___x_2658_; uint8_t v___x_2659_; 
v___x_2657_ = lean_usize_of_nat(v___x_2655_);
v___x_2658_ = lean_unbox(v___y_2610_);
lean_dec(v___y_2610_);
v___x_2659_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Structural_argsInGroup_spec__3(v___x_2658_, v___x_2540_, v___y_2618_, v___x_2617_, v___x_2657_);
if (v___x_2659_ == 0)
{
lean_del_object(v___x_2604_);
goto v___jp_2620_;
}
else
{
lean_object* v___x_2661_; 
lean_dec(v___y_2618_);
lean_del_object(v___x_2608_);
lean_del_object(v___x_2594_);
lean_dec(v_val_2576_);
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 1, v___x_2590_);
lean_ctor_set(v___x_2604_, 0, v___x_2570_);
v___x_2661_ = v___x_2604_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v___x_2570_);
lean_ctor_set(v_reuseFailAlloc_2662_, 1, v___x_2590_);
v___x_2661_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
v_a_2557_ = v___x_2661_;
goto v___jp_2556_;
}
}
}
}
v___jp_2620_:
{
uint8_t v___x_2621_; 
v___x_2621_ = l_Array_allDiff___at___00Lean_Elab_Structural_getRecArgInfo_spec__3(v___y_2618_);
if (v___x_2621_ == 0)
{
lean_object* v___x_2623_; 
lean_dec(v___y_2618_);
lean_del_object(v___x_2594_);
lean_dec(v_val_2576_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 1, v___x_2590_);
lean_ctor_set(v___x_2608_, 0, v___x_2570_);
v___x_2623_ = v___x_2608_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v___x_2570_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v___x_2590_);
v___x_2623_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
v_a_2557_ = v___x_2623_;
goto v___jp_2556_;
}
}
else
{
lean_object* v___y_2625_; uint8_t v___y_2626_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_hasBadIndexDep_x3f(v_ys_2541_, v___y_2618_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
v___y_2625_ = _res.v0;
v___y_2626_ = _res.v1;
}
if (v___y_2626_ == 0)
{
if (lean_obj_tag(v___y_2625_) == 1)
{
lean_object* v___x_2628_; 
lean_dec_ref_known(v___y_2625_, 1);
lean_dec(v___y_2618_);
lean_del_object(v___x_2594_);
lean_dec(v_val_2576_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 1, v___x_2590_);
lean_ctor_set(v___x_2608_, 0, v___x_2570_);
v___x_2628_ = v___x_2608_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v___x_2570_);
lean_ctor_set(v_reuseFailAlloc_2629_, 1, v___x_2590_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
v_a_2557_ = v___x_2628_;
goto v___jp_2556_;
}
}
else
{
lean_object* v_fnName_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2647_; 
lean_dec(v___y_2625_);
lean_dec_ref(v___x_2539_);
v_fnName_2630_ = lean_ctor_get(v_recArgInfo_2543_, 0);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_recArgInfo_2543_);
if (v_isSharedCheck_2647_ == 0)
{
lean_object* v_unused_2648_; lean_object* v_unused_2649_; lean_object* v_unused_2650_; lean_object* v_unused_2651_; lean_object* v_unused_2652_; 
v_unused_2648_ = lean_ctor_get(v_recArgInfo_2543_, 5);
lean_dec(v_unused_2648_);
v_unused_2649_ = lean_ctor_get(v_recArgInfo_2543_, 4);
lean_dec(v_unused_2649_);
v_unused_2650_ = lean_ctor_get(v_recArgInfo_2543_, 3);
lean_dec(v_unused_2650_);
v_unused_2651_ = lean_ctor_get(v_recArgInfo_2543_, 2);
lean_dec(v_unused_2651_);
v_unused_2652_ = lean_ctor_get(v_recArgInfo_2543_, 1);
lean_dec(v_unused_2652_);
v___x_2632_ = v_recArgInfo_2543_;
v_isShared_2633_ = v_isSharedCheck_2647_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_fnName_2630_);
lean_dec(v_recArgInfo_2543_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2647_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
size_t v_sz_2634_; lean_object* v___x_2635_; lean_object* v___x_2637_; 
v_sz_2634_ = lean_array_size(v___y_2618_);
v___x_2635_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_argsInGroup_spec__2(v___x_2542_, v_sz_2634_, v___x_2617_, v___y_2618_);
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 5, v_val_2576_);
lean_ctor_set(v___x_2632_, 4, v_group_2546_);
lean_ctor_set(v___x_2632_, 3, v___x_2635_);
lean_ctor_set(v___x_2632_, 2, v___x_2545_);
lean_ctor_set(v___x_2632_, 1, v___x_2544_);
v___x_2637_ = v___x_2632_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v_fnName_2630_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v___x_2544_);
lean_ctor_set(v_reuseFailAlloc_2646_, 2, v___x_2545_);
lean_ctor_set(v_reuseFailAlloc_2646_, 3, v___x_2635_);
lean_ctor_set(v_reuseFailAlloc_2646_, 4, v_group_2546_);
lean_ctor_set(v_reuseFailAlloc_2646_, 5, v_val_2576_);
v___x_2637_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
lean_object* v___x_2639_; 
if (v_isShared_2595_ == 0)
{
lean_ctor_set_tag(v___x_2594_, 1);
lean_ctor_set(v___x_2594_, 0, v___x_2637_);
v___x_2639_ = v___x_2594_;
goto v_reusejp_2638_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2637_);
v___x_2639_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2638_;
}
v_reusejp_2638_:
{
lean_object* v___x_2640_; lean_object* v___x_2642_; 
v___x_2640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2639_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 1, v___x_2590_);
lean_ctor_set(v___x_2608_, 0, v___x_2640_);
v___x_2642_ = v___x_2608_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2644_; 
v_reuseFailAlloc_2644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2644_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2644_, 1, v___x_2590_);
v___x_2642_ = v_reuseFailAlloc_2644_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
uint8_t v_tag_2643_; 
v_tag_2643_ = 0;
struct lean_results_1 _res = {v___x_2642_, v_tag_2643_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2653_; 
lean_dec(v___y_2618_);
lean_del_object(v___x_2608_);
lean_del_object(v___x_2594_);
lean_dec_ref(v___x_2590_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_tag_2653_ = 1;
struct lean_results_1 _res = {v___y_2625_, v_tag_2653_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2663_; 
lean_dec(v___y_2610_);
lean_del_object(v___x_2608_);
lean_del_object(v___x_2604_);
lean_del_object(v___x_2594_);
lean_dec_ref(v___x_2590_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_tag_2663_ = 1;
struct lean_results_1 _res = {v___y_2618_, v_tag_2663_};
return _res;
}
}
}
else
{
uint8_t v_tag_2664_; 
lean_del_object(v___x_2608_);
lean_del_object(v___x_2604_);
lean_dec(v_fst_2602_);
lean_del_object(v___x_2594_);
lean_dec_ref(v___x_2590_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_tag_2664_ = 1;
struct lean_results_1 _res = {v___y_2610_, v_tag_2664_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2668_; 
lean_dec(v___y_2596_);
lean_del_object(v___x_2594_);
lean_dec_ref(v___x_2590_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_tag_2668_ = 1;
struct lean_results_1 _res = {v___y_2599_, v_tag_2668_};
return _res;
}
}
else
{
uint8_t v_tag_2669_; 
lean_del_object(v___x_2594_);
lean_dec_ref(v___x_2590_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_tag_2669_ = 1;
struct lean_results_1 _res = {v___y_2596_, v_tag_2669_};
return _res;
}
}
}
else
{
lean_object* v_a_2671_; uint8_t v_tag_2672_; 
lean_dec_ref(v___x_2590_);
lean_dec(v_val_2576_);
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
v_a_2671_ = lean_ctor_get(v___x_2591_, 0);
lean_inc(v_a_2671_);
lean_dec_ref_known(v___x_2591_, 1);
v_tag_2672_ = 1;
struct lean_results_1 _res = {v_a_2671_, v_tag_2672_};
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
lean_dec_ref(v_group_2546_);
lean_dec(v___x_2545_);
lean_dec_ref(v___x_2544_);
lean_dec_ref(v_recArgInfo_2543_);
lean_dec_ref(v___x_2539_);
goto v___jp_2571_;
}
v___jp_2571_:
{
lean_object* v___x_2573_; 
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 0, v___x_2570_);
v___x_2573_ = v___x_2566_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v___x_2570_);
lean_ctor_set(v_reuseFailAlloc_2575_, 1, v_snd_2564_);
v___x_2573_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
uint8_t v_tag_2574_; 
v_tag_2574_ = 0;
struct lean_results_1 _res = {v___x_2573_, v_tag_2574_};
return _res;
}
}
}
}
v___jp_2556_:
{
size_t v___x_2558_; size_t v___x_2559_; 
v___x_2558_ = ((size_t)1ULL);
v___x_2559_ = lean_usize_add(v_i_2549_, v___x_2558_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4_spec__4(v___x_2539_, v_ys_2541_, v___x_2542_, v_recArgInfo_2543_, v___x_2544_, v___x_2545_, v_group_2546_, v___x_2540_, v_as_2547_, v_sz_2548_, v___x_2559_, v_a_2557_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4___boxed(lean_object** _args){
lean_object* v___x_2681_ = _args[0];
lean_object* v___x_2682_ = _args[1];
lean_object* v_ys_2683_ = _args[2];
lean_object* v___x_2684_ = _args[3];
lean_object* v_recArgInfo_2685_ = _args[4];
lean_object* v___x_2686_ = _args[5];
lean_object* v___x_2687_ = _args[6];
lean_object* v_group_2688_ = _args[7];
lean_object* v_as_2689_ = _args[8];
lean_object* v_sz_2690_ = _args[9];
lean_object* v_i_2691_ = _args[10];
lean_object* v_b_2692_ = _args[11];
lean_object* v___y_2693_ = _args[12];
lean_object* v___y_2694_ = _args[13];
lean_object* v___y_2695_ = _args[14];
lean_object* v___y_2696_ = _args[15];
lean_object* v___y_2697_ = _args[16];
_start:
{
size_t v_sz_boxed_2698_; size_t v_i_boxed_2699_; lean_object* v_res_2700_; 
v_sz_boxed_2698_ = lean_unbox_usize(v_sz_2690_);
lean_dec(v_sz_2690_);
v_i_boxed_2699_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4(v___x_2681_, v___x_2682_, v_ys_2683_, v___x_2684_, v_recArgInfo_2685_, v___x_2686_, v___x_2687_, v_group_2688_, v_as_2689_, v_sz_boxed_2698_, v_i_boxed_2699_, v_b_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec_ref(v_as_2689_);
lean_dec_ref(v___x_2684_);
lean_dec_ref(v_ys_2683_);
lean_dec(v___x_2682_);
return v_res_2700_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___lam__0(lean_object* v_group_2701_, lean_object* v_fixedParamPerm_2702_, lean_object* v_xs_2703_, lean_object* v___x_2704_, lean_object* v_recArgPos_2705_, lean_object* v_a_2706_, lean_object* v___x_2707_, lean_object* v___x_2708_, lean_object* v_ys_2709_, lean_object* v_x_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_){
_start:
{
lean_object* v_toIndGroupInfo_2716_; lean_object* v_all_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2740_; 
v_toIndGroupInfo_2716_ = lean_ctor_get(v_group_2701_, 0);
lean_inc_ref(v_toIndGroupInfo_2716_);
v_all_2717_ = lean_ctor_get(v_toIndGroupInfo_2716_, 0);
lean_inc_ref(v_ys_2709_);
lean_inc_ref(v_fixedParamPerm_2702_);
v___x_2718_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_fixedParamPerm_2702_, v_xs_2703_, v_ys_2709_);
v___x_2719_ = lean_array_get(v___x_2704_, v___x_2718_, v_recArgPos_2705_);
v___x_2720_ = lean_array_get_size(v_all_2717_);
v___x_2721_ = l_Lean_Elab_Structural_IndGroupInfo_numMotives(v_toIndGroupInfo_2716_);
v_isSharedCheck_2740_ = !lean_is_exclusive(v_toIndGroupInfo_2716_);
if (v_isSharedCheck_2740_ == 0)
{
lean_object* v_unused_2741_; lean_object* v_unused_2742_; 
v_unused_2741_ = lean_ctor_get(v_toIndGroupInfo_2716_, 1);
lean_dec(v_unused_2741_);
v_unused_2742_ = lean_ctor_get(v_toIndGroupInfo_2716_, 0);
lean_dec(v_unused_2742_);
v___x_2723_ = v_toIndGroupInfo_2716_;
v_isShared_2724_ = v_isSharedCheck_2740_;
goto v_resetjp_2722_;
}
else
{
lean_dec(v_toIndGroupInfo_2716_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2740_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v___x_2725_; lean_object* v___x_2727_; 
v___x_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2720_);
if (v_isShared_2724_ == 0)
{
lean_ctor_set(v___x_2723_, 1, v___x_2721_);
lean_ctor_set(v___x_2723_, 0, v___x_2725_);
v___x_2727_ = v___x_2723_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v___x_2725_);
lean_ctor_set(v_reuseFailAlloc_2739_, 1, v___x_2721_);
v___x_2727_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
lean_object* v___x_2728_; lean_object* v___x_2729_; size_t v_sz_2730_; size_t v___x_2731_; lean_object* v___y_2732_; uint8_t v___y_2733_; 
v___x_2728_ = lean_box(0);
v___x_2729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2729_, 0, v___x_2728_);
lean_ctor_set(v___x_2729_, 1, v___x_2727_);
v_sz_2730_ = lean_array_size(v_a_2706_);
v___x_2731_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_argsInGroup_spec__4(v___x_2719_, v___x_2707_, v_ys_2709_, v___x_2718_, v___x_2708_, v_fixedParamPerm_2702_, v_recArgPos_2705_, v_group_2701_, v_a_2706_, v_sz_2730_, v___x_2731_, v___x_2729_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_);
v___y_2732_ = _res.v0;
v___y_2733_ = _res.v1;
}
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_ys_2709_);
if (v___y_2733_ == 0)
{
lean_object* v_fst_2734_; 
v_fst_2734_ = lean_ctor_get(v___y_2732_, 0);
lean_inc(v_fst_2734_);
lean_dec(v___y_2732_);
if (!lean_is_scalar(v_fst_2734_))
{
lean_object* v_val_2736_; uint8_t v_tag_2737_; 
v_val_2736_ = lean_ctor_get(v_fst_2734_, 0);
lean_inc(v_val_2736_);
lean_dec_ref_known(v_fst_2734_, 1);
v_tag_2737_ = 0;
struct lean_results_1 _res = {v_val_2736_, v_tag_2737_};
return _res;
}
else
{
uint8_t v_tag_2735_; 
v_tag_2735_ = 0;
struct lean_results_1 _res = {v___x_2728_, v_tag_2735_};
return _res;
}
}
else
{
uint8_t v_tag_2738_; 
v_tag_2738_ = 1;
struct lean_results_1 _res = {v___y_2732_, v_tag_2738_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___lam__0___boxed(lean_object* v_group_2743_, lean_object* v_fixedParamPerm_2744_, lean_object* v_xs_2745_, lean_object* v___x_2746_, lean_object* v_recArgPos_2747_, lean_object* v_a_2748_, lean_object* v___x_2749_, lean_object* v___x_2750_, lean_object* v_ys_2751_, lean_object* v_x_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_){
_start:
{
lean_object* v_res_2758_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___lam__0(v_group_2743_, v_fixedParamPerm_2744_, v_xs_2745_, v___x_2746_, v_recArgPos_2747_, v_a_2748_, v___x_2749_, v___x_2750_, v_ys_2751_, v_x_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_);
v_res_2758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2758_, 0, _res.v0);
}
lean_dec(v___y_2756_);
lean_dec_ref(v___y_2755_);
lean_dec(v___y_2754_);
lean_dec_ref(v___y_2753_);
lean_dec_ref(v_x_2752_);
lean_dec(v___x_2749_);
lean_dec_ref(v_a_2748_);
lean_dec_ref(v___x_2746_);
lean_dec_ref(v_xs_2745_);
return v_res_2758_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6(lean_object* v_group_2759_, lean_object* v_a_2760_, lean_object* v_xs_2761_, lean_object* v_value_2762_, lean_object* v_as_2763_, size_t v_i_2764_, size_t v_stop_2765_, lean_object* v_b_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_){
_start:
{
lean_object* v_a_2773_; lean_object* v_val_2779_; uint8_t v___x_2781_; 
v___x_2781_ = lean_usize_dec_eq(v_i_2764_, v_stop_2765_);
if (v___x_2781_ == 0)
{
lean_object* v___x_2782_; lean_object* v_fixedParamPerm_2783_; lean_object* v_recArgPos_2784_; lean_object* v_indGroupInst_2785_; lean_object* v___x_2786_; lean_object* v___y_2787_; uint8_t v___y_2788_; 
v___x_2782_ = lean_array_uget_borrowed(v_as_2763_, v_i_2764_);
v_fixedParamPerm_2783_ = lean_ctor_get(v___x_2782_, 1);
v_recArgPos_2784_ = lean_ctor_get(v___x_2782_, 2);
v_indGroupInst_2785_ = lean_ctor_get(v___x_2782_, 4);
v___x_2786_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_indGroupInst_2785_);
lean_inc_ref(v_group_2759_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_IndGroupInst_isDefEq(v_group_2759_, v_indGroupInst_2785_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
if (v___y_2788_ == 0)
{
uint8_t v___x_2789_; 
v___x_2789_ = lean_unbox(v___y_2787_);
lean_dec(v___y_2787_);
if (v___x_2789_ == 0)
{
lean_object* v___x_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v___x_2790_ = lean_array_get_size(v_a_2760_);
v___x_2791_ = lean_unsigned_to_nat(0u);
v___x_2792_ = lean_nat_dec_eq(v___x_2790_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_object* v___f_2793_; lean_object* v___y_2794_; uint8_t v___y_2795_; 
lean_inc(v___x_2782_);
lean_inc_ref(v_a_2760_);
lean_inc(v_recArgPos_2784_);
lean_inc_ref(v_xs_2761_);
lean_inc_ref(v_fixedParamPerm_2783_);
lean_inc_ref(v_group_2759_);
v___f_2793_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___lam__0___boxed), 15, 8);
lean_closure_set(v___f_2793_, 0, v_group_2759_);
lean_closure_set(v___f_2793_, 1, v_fixedParamPerm_2783_);
lean_closure_set(v___f_2793_, 2, v_xs_2761_);
lean_closure_set(v___f_2793_, 3, v___x_2786_);
lean_closure_set(v___f_2793_, 4, v_recArgPos_2784_);
lean_closure_set(v___f_2793_, 5, v_a_2760_);
lean_closure_set(v___f_2793_, 6, v___x_2790_);
lean_closure_set(v___f_2793_, 7, v___x_2782_);
lean_inc_ref(v_value_2762_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_prettyRecArg_spec__0___redArg(v_value_2762_, v___f_2793_, v___x_2792_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_);
v___y_2794_ = _res.v0;
v___y_2795_ = _res.v1;
}
if (v___y_2795_ == 0)
{
if (!lean_is_scalar(v___y_2794_))
{
lean_object* v_val_2796_; 
v_val_2796_ = lean_ctor_get(v___y_2794_, 0);
lean_inc(v_val_2796_);
lean_dec_ref_known(v___y_2794_, 1);
v_val_2779_ = v_val_2796_;
goto v___jp_2778_;
}
else
{
v_a_2773_ = v_b_2766_;
goto v___jp_2772_;
}
}
else
{
uint8_t v_tag_2797_; 
lean_dec_ref(v_b_2766_);
lean_dec_ref(v_value_2762_);
lean_dec_ref(v_xs_2761_);
lean_dec_ref(v_a_2760_);
lean_dec_ref(v_group_2759_);
v_tag_2797_ = 1;
struct lean_results_1 _res = {v___y_2794_, v_tag_2797_};
return _res;
}
}
else
{
v_a_2773_ = v_b_2766_;
goto v___jp_2772_;
}
}
else
{
lean_inc(v___x_2782_);
v_val_2779_ = v___x_2782_;
goto v___jp_2778_;
}
}
else
{
uint8_t v_tag_2798_; 
lean_dec_ref(v_b_2766_);
lean_dec_ref(v_value_2762_);
lean_dec_ref(v_xs_2761_);
lean_dec_ref(v_a_2760_);
lean_dec_ref(v_group_2759_);
v_tag_2798_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2798_};
return _res;
}
}
else
{
uint8_t v_tag_2799_; 
lean_dec_ref(v_value_2762_);
lean_dec_ref(v_xs_2761_);
lean_dec_ref(v_a_2760_);
lean_dec_ref(v_group_2759_);
v_tag_2799_ = 0;
struct lean_results_1 _res = {v_b_2766_, v_tag_2799_};
return _res;
}
v___jp_2772_:
{
size_t v___x_2774_; size_t v___x_2775_; 
v___x_2774_ = ((size_t)1ULL);
v___x_2775_ = lean_usize_add(v_i_2764_, v___x_2774_);
v_i_2764_ = v___x_2775_;
v_b_2766_ = v_a_2773_;
goto _start;
}
v___jp_2778_:
{
lean_object* v___x_2780_; 
v___x_2780_ = lean_array_push(v_b_2766_, v_val_2779_);
v_a_2773_ = v___x_2780_;
goto v___jp_2772_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6___boxed(lean_object* v_group_2800_, lean_object* v_a_2801_, lean_object* v_xs_2802_, lean_object* v_value_2803_, lean_object* v_as_2804_, lean_object* v_i_2805_, lean_object* v_stop_2806_, lean_object* v_b_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
size_t v_i_boxed_2813_; size_t v_stop_boxed_2814_; lean_object* v_res_2815_; 
v_i_boxed_2813_ = lean_unbox_usize(v_i_2805_);
lean_dec(v_i_2805_);
v_stop_boxed_2814_ = lean_unbox_usize(v_stop_2806_);
lean_dec(v_stop_2806_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6(v_group_2800_, v_a_2801_, v_xs_2802_, v_value_2803_, v_as_2804_, v_i_boxed_2813_, v_stop_boxed_2814_, v_b_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_);
v_res_2815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2815_, 0, _res.v0);
}
lean_dec(v___y_2811_);
lean_dec_ref(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec_ref(v_as_2804_);
return v_res_2815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5(lean_object* v_group_2816_, lean_object* v_a_2817_, lean_object* v_xs_2818_, lean_object* v_value_2819_, lean_object* v_as_2820_, lean_object* v_start_2821_, lean_object* v_stop_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_){
_start:
{
lean_object* v___x_2828_; uint8_t v___x_2829_; 
v___x_2828_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__4));
v___x_2829_ = lean_nat_dec_lt(v_start_2821_, v_stop_2822_);
if (v___x_2829_ == 0)
{
uint8_t v_tag_2830_; 
lean_dec_ref(v_value_2819_);
lean_dec_ref(v_xs_2818_);
lean_dec_ref(v_a_2817_);
lean_dec_ref(v_group_2816_);
v_tag_2830_ = 0;
struct lean_results_1 _res = {v___x_2828_, v_tag_2830_};
return _res;
}
else
{
lean_object* v___x_2831_; uint8_t v___x_2832_; 
v___x_2831_ = lean_array_get_size(v_as_2820_);
v___x_2832_ = lean_nat_dec_le(v_stop_2822_, v___x_2831_);
if (v___x_2832_ == 0)
{
uint8_t v___x_2833_; 
v___x_2833_ = lean_nat_dec_lt(v_start_2821_, v___x_2831_);
if (v___x_2833_ == 0)
{
uint8_t v_tag_2834_; 
lean_dec_ref(v_value_2819_);
lean_dec_ref(v_xs_2818_);
lean_dec_ref(v_a_2817_);
lean_dec_ref(v_group_2816_);
v_tag_2834_ = 0;
struct lean_results_1 _res = {v___x_2828_, v_tag_2834_};
return _res;
}
else
{
size_t v___x_2835_; size_t v___x_2836_; 
v___x_2835_ = lean_usize_of_nat(v_start_2821_);
v___x_2836_ = lean_usize_of_nat(v___x_2831_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6(v_group_2816_, v_a_2817_, v_xs_2818_, v_value_2819_, v_as_2820_, v___x_2835_, v___x_2836_, v___x_2828_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
}
}
else
{
size_t v___x_2839_; size_t v___x_2840_; 
v___x_2839_ = lean_usize_of_nat(v_start_2821_);
v___x_2840_ = lean_usize_of_nat(v_stop_2822_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5_spec__6(v_group_2816_, v_a_2817_, v_xs_2818_, v_value_2819_, v_as_2820_, v___x_2839_, v___x_2840_, v___x_2828_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5___boxed(lean_object* v_group_2843_, lean_object* v_a_2844_, lean_object* v_xs_2845_, lean_object* v_value_2846_, lean_object* v_as_2847_, lean_object* v_start_2848_, lean_object* v_stop_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_){
_start:
{
lean_object* v_res_2855_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5(v_group_2843_, v_a_2844_, v_xs_2845_, v_value_2846_, v_as_2847_, v_start_2848_, v_stop_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_);
v_res_2855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2855_, 0, _res.v0);
}
lean_dec(v___y_2853_);
lean_dec_ref(v___y_2852_);
lean_dec(v___y_2851_);
lean_dec_ref(v___y_2850_);
lean_dec(v_stop_2849_);
lean_dec(v_start_2848_);
lean_dec_ref(v_as_2847_);
return v_res_2855_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_argsInGroup(lean_object* v_group_2856_, lean_object* v_xs_2857_, lean_object* v_value_2858_, lean_object* v_recArgInfos_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_){
_start:
{
lean_object* v___y_2865_; uint8_t v___y_2866_; 
lean_inc_ref(v_group_2856_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_IndGroupInst_nestedTypeFormers(v_group_2856_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_);
v___y_2865_ = _res.v0;
v___y_2866_ = _res.v1;
}
if (v___y_2866_ == 0)
{
lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2867_ = lean_unsigned_to_nat(0u);
v___x_2868_ = lean_array_get_size(v_recArgInfos_2859_);
return l_Array_filterMapM___at___00Lean_Elab_Structural_argsInGroup_spec__5(v_group_2856_, v___y_2865_, v_xs_2857_, v_value_2858_, v_recArgInfos_2859_, v___x_2867_, v___x_2868_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_);
}
else
{
uint8_t v_tag_2871_; 
lean_dec_ref(v_value_2858_);
lean_dec_ref(v_xs_2857_);
lean_dec_ref(v_group_2856_);
v_tag_2871_ = 1;
struct lean_results_1 _res = {v___y_2865_, v_tag_2871_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_argsInGroup___boxed(lean_object* v_group_2872_, lean_object* v_xs_2873_, lean_object* v_value_2874_, lean_object* v_recArgInfos_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v_res_2881_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_argsInGroup(v_group_2872_, v_xs_2873_, v_value_2874_, v_recArgInfos_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_);
v_res_2881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2881_, 0, _res.v0);
}
lean_dec(v_a_2879_);
lean_dec_ref(v_a_2878_);
lean_dec(v_a_2877_);
lean_dec_ref(v_a_2876_);
lean_dec_ref(v_recArgInfos_2875_);
return v_res_2881_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_maxCombinationSize(void){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = lean_unsigned_to_nat(10u);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg(lean_object* v_xss_2885_, lean_object* v_i_2886_, lean_object* v_acc_2887_){
_start:
{
lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2888_ = lean_array_get_size(v_xss_2885_);
v___x_2889_ = lean_nat_dec_lt(v_i_2886_, v___x_2888_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; 
v___x_2890_ = lean_unsigned_to_nat(1u);
v___x_2891_ = lean_mk_empty_array_with_capacity(v___x_2890_);
v___x_2892_ = lean_array_push(v___x_2891_, v_acc_2887_);
return v___x_2892_;
}
else
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; uint8_t v___x_2897_; 
v___x_2893_ = lean_array_fget_borrowed(v_xss_2885_, v_i_2886_);
v___x_2894_ = lean_unsigned_to_nat(0u);
v___x_2895_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg___closed__0));
v___x_2896_ = lean_array_get_size(v___x_2893_);
v___x_2897_ = lean_nat_dec_lt(v___x_2894_, v___x_2896_);
if (v___x_2897_ == 0)
{
lean_dec_ref(v_acc_2887_);
return v___x_2895_;
}
else
{
size_t v___x_2898_; size_t v___x_2899_; lean_object* v___x_2900_; 
v___x_2898_ = ((size_t)0ULL);
v___x_2899_ = lean_usize_of_nat(v___x_2896_);
v___x_2900_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg(v_i_2886_, v_acc_2887_, v_xss_2885_, v___x_2893_, v___x_2898_, v___x_2899_, v___x_2895_);
return v___x_2900_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg(lean_object* v_i_2901_, lean_object* v_acc_2902_, lean_object* v_xss_2903_, lean_object* v_as_2904_, size_t v_i_2905_, size_t v_stop_2906_, lean_object* v_b_2907_){
_start:
{
uint8_t v___x_2908_; 
v___x_2908_ = lean_usize_dec_eq(v_i_2905_, v_stop_2906_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; size_t v___x_2915_; size_t v___x_2916_; 
v___x_2909_ = lean_array_uget_borrowed(v_as_2904_, v_i_2905_);
v___x_2910_ = lean_unsigned_to_nat(1u);
v___x_2911_ = lean_nat_add(v_i_2901_, v___x_2910_);
lean_inc(v___x_2909_);
lean_inc_ref(v_acc_2902_);
v___x_2912_ = lean_array_push(v_acc_2902_, v___x_2909_);
v___x_2913_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg(v_xss_2903_, v___x_2911_, v___x_2912_);
lean_dec(v___x_2911_);
v___x_2914_ = l_Array_append___redArg(v_b_2907_, v___x_2913_);
lean_dec_ref(v___x_2913_);
v___x_2915_ = ((size_t)1ULL);
v___x_2916_ = lean_usize_add(v_i_2905_, v___x_2915_);
v_i_2905_ = v___x_2916_;
v_b_2907_ = v___x_2914_;
goto _start;
}
else
{
lean_dec_ref(v_acc_2902_);
return v_b_2907_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg___boxed(lean_object* v_i_2918_, lean_object* v_acc_2919_, lean_object* v_xss_2920_, lean_object* v_as_2921_, lean_object* v_i_2922_, lean_object* v_stop_2923_, lean_object* v_b_2924_){
_start:
{
size_t v_i_boxed_2925_; size_t v_stop_boxed_2926_; lean_object* v_res_2927_; 
v_i_boxed_2925_ = lean_unbox_usize(v_i_2922_);
lean_dec(v_i_2922_);
v_stop_boxed_2926_ = lean_unbox_usize(v_stop_2923_);
lean_dec(v_stop_2923_);
v_res_2927_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg(v_i_2918_, v_acc_2919_, v_xss_2920_, v_as_2921_, v_i_boxed_2925_, v_stop_boxed_2926_, v_b_2924_);
lean_dec_ref(v_as_2921_);
lean_dec_ref(v_xss_2920_);
lean_dec(v_i_2918_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg___boxed(lean_object* v_xss_2928_, lean_object* v_i_2929_, lean_object* v_acc_2930_){
_start:
{
lean_object* v_res_2931_; 
v_res_2931_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg(v_xss_2928_, v_i_2929_, v_acc_2930_);
lean_dec(v_i_2929_);
lean_dec_ref(v_xss_2928_);
return v_res_2931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go(lean_object* v_00_u03b1_2932_, lean_object* v_xss_2933_, lean_object* v_i_2934_, lean_object* v_acc_2935_){
_start:
{
lean_object* v___x_2936_; 
v___x_2936_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg(v_xss_2933_, v_i_2934_, v_acc_2935_);
return v___x_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___boxed(lean_object* v_00_u03b1_2937_, lean_object* v_xss_2938_, lean_object* v_i_2939_, lean_object* v_acc_2940_){
_start:
{
lean_object* v_res_2941_; 
v_res_2941_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go(v_00_u03b1_2937_, v_xss_2938_, v_i_2939_, v_acc_2940_);
lean_dec(v_i_2939_);
lean_dec_ref(v_xss_2938_);
return v_res_2941_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0(lean_object* v_00_u03b1_2942_, lean_object* v_i_2943_, lean_object* v_acc_2944_, lean_object* v_xss_2945_, lean_object* v_as_2946_, size_t v_i_2947_, size_t v_stop_2948_, lean_object* v_b_2949_){
_start:
{
lean_object* v___x_2950_; 
v___x_2950_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___redArg(v_i_2943_, v_acc_2944_, v_xss_2945_, v_as_2946_, v_i_2947_, v_stop_2948_, v_b_2949_);
return v___x_2950_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0___boxed(lean_object* v_00_u03b1_2951_, lean_object* v_i_2952_, lean_object* v_acc_2953_, lean_object* v_xss_2954_, lean_object* v_as_2955_, lean_object* v_i_2956_, lean_object* v_stop_2957_, lean_object* v_b_2958_){
_start:
{
size_t v_i_boxed_2959_; size_t v_stop_boxed_2960_; lean_object* v_res_2961_; 
v_i_boxed_2959_ = lean_unbox_usize(v_i_2956_);
lean_dec(v_i_2956_);
v_stop_boxed_2960_ = lean_unbox_usize(v_stop_2957_);
lean_dec(v_stop_2957_);
v_res_2961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go_spec__0(v_00_u03b1_2951_, v_i_2952_, v_acc_2953_, v_xss_2954_, v_as_2955_, v_i_boxed_2959_, v_stop_boxed_2960_, v_b_2958_);
lean_dec_ref(v_as_2955_);
lean_dec_ref(v_xss_2954_);
lean_dec(v_i_2952_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg(lean_object* v_as_2962_, size_t v_i_2963_, size_t v_stop_2964_, lean_object* v_b_2965_){
_start:
{
uint8_t v___x_2966_; 
v___x_2966_ = lean_usize_dec_eq(v_i_2963_, v_stop_2964_);
if (v___x_2966_ == 0)
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; size_t v___x_2970_; size_t v___x_2971_; 
v___x_2967_ = lean_array_uget_borrowed(v_as_2962_, v_i_2963_);
v___x_2968_ = lean_array_get_size(v___x_2967_);
v___x_2969_ = lean_nat_mul(v_b_2965_, v___x_2968_);
lean_dec(v_b_2965_);
v___x_2970_ = ((size_t)1ULL);
v___x_2971_ = lean_usize_add(v_i_2963_, v___x_2970_);
v_i_2963_ = v___x_2971_;
v_b_2965_ = v___x_2969_;
goto _start;
}
else
{
return v_b_2965_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg___boxed(lean_object* v_as_2973_, lean_object* v_i_2974_, lean_object* v_stop_2975_, lean_object* v_b_2976_){
_start:
{
size_t v_i_boxed_2977_; size_t v_stop_boxed_2978_; lean_object* v_res_2979_; 
v_i_boxed_2977_ = lean_unbox_usize(v_i_2974_);
lean_dec(v_i_2974_);
v_stop_boxed_2978_ = lean_unbox_usize(v_stop_2975_);
lean_dec(v_stop_2975_);
v_res_2979_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg(v_as_2973_, v_i_boxed_2977_, v_stop_boxed_2978_, v_b_2976_);
lean_dec_ref(v_as_2973_);
return v_res_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations___redArg(lean_object* v_xss_2980_){
_start:
{
lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___y_2985_; lean_object* v___x_2991_; uint8_t v___x_2992_; 
v___x_2981_ = lean_unsigned_to_nat(10u);
v___x_2982_ = lean_unsigned_to_nat(1u);
v___x_2983_ = lean_unsigned_to_nat(0u);
v___x_2991_ = lean_array_get_size(v_xss_2980_);
v___x_2992_ = lean_nat_dec_lt(v___x_2983_, v___x_2991_);
if (v___x_2992_ == 0)
{
v___y_2985_ = v___x_2982_;
goto v___jp_2984_;
}
else
{
size_t v___x_2993_; size_t v___x_2994_; lean_object* v___x_2995_; 
v___x_2993_ = ((size_t)0ULL);
v___x_2994_ = lean_usize_of_nat(v___x_2991_);
v___x_2995_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg(v_xss_2980_, v___x_2993_, v___x_2994_, v___x_2982_);
v___y_2985_ = v___x_2995_;
goto v___jp_2984_;
}
v___jp_2984_:
{
uint8_t v___x_2986_; 
v___x_2986_ = lean_nat_dec_lt(v___x_2981_, v___y_2985_);
lean_dec(v___y_2985_);
if (v___x_2986_ == 0)
{
lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
v___x_2987_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_dedup___redArg___closed__0));
v___x_2988_ = l___private_Lean_Elab_PreDefinition_Structural_FindRecArg_0__Lean_Elab_Structural_allCombinations_go___redArg(v_xss_2980_, v___x_2983_, v___x_2987_);
v___x_2989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2988_);
return v___x_2989_;
}
else
{
lean_object* v___x_2990_; 
v___x_2990_ = lean_box(0);
return v___x_2990_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations___redArg___boxed(lean_object* v_xss_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = l_Lean_Elab_Structural_allCombinations___redArg(v_xss_2996_);
lean_dec_ref(v_xss_2996_);
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations(lean_object* v_00_u03b1_2998_, lean_object* v_xss_2999_){
_start:
{
lean_object* v___x_3000_; 
v___x_3000_ = l_Lean_Elab_Structural_allCombinations___redArg(v_xss_2999_);
return v___x_3000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_allCombinations___boxed(lean_object* v_00_u03b1_3001_, lean_object* v_xss_3002_){
_start:
{
lean_object* v_res_3003_; 
v_res_3003_ = l_Lean_Elab_Structural_allCombinations(v_00_u03b1_3001_, v_xss_3002_);
lean_dec_ref(v_xss_3002_);
return v_res_3003_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0(lean_object* v_00_u03b1_3004_, lean_object* v_as_3005_, size_t v_i_3006_, size_t v_stop_3007_, lean_object* v_b_3008_){
_start:
{
lean_object* v___x_3009_; 
v___x_3009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___redArg(v_as_3005_, v_i_3006_, v_stop_3007_, v_b_3008_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0___boxed(lean_object* v_00_u03b1_3010_, lean_object* v_as_3011_, lean_object* v_i_3012_, lean_object* v_stop_3013_, lean_object* v_b_3014_){
_start:
{
size_t v_i_boxed_3015_; size_t v_stop_boxed_3016_; lean_object* v_res_3017_; 
v_i_boxed_3015_ = lean_unbox_usize(v_i_3012_);
lean_dec(v_i_3012_);
v_stop_boxed_3016_ = lean_unbox_usize(v_stop_3013_);
lean_dec(v_stop_3013_);
v_res_3017_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_allCombinations_spec__0(v_00_u03b1_3010_, v_as_3011_, v_i_boxed_3015_, v_stop_boxed_3016_, v_b_3014_);
lean_dec_ref(v_as_3011_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7(lean_object* v_as_3018_, size_t v_i_3019_, size_t v_stop_3020_, lean_object* v_b_3021_){
_start:
{
uint8_t v___x_3022_; 
v___x_3022_ = lean_usize_dec_eq(v_i_3019_, v_stop_3020_);
if (v___x_3022_ == 0)
{
lean_object* v___x_3023_; lean_object* v___x_3024_; size_t v___x_3025_; size_t v___x_3026_; 
v___x_3023_ = lean_array_uget_borrowed(v_as_3018_, v_i_3019_);
v___x_3024_ = l_Array_append___redArg(v_b_3021_, v___x_3023_);
v___x_3025_ = ((size_t)1ULL);
v___x_3026_ = lean_usize_add(v_i_3019_, v___x_3025_);
v_i_3019_ = v___x_3026_;
v_b_3021_ = v___x_3024_;
goto _start;
}
else
{
return v_b_3021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7___boxed(lean_object* v_as_3028_, lean_object* v_i_3029_, lean_object* v_stop_3030_, lean_object* v_b_3031_){
_start:
{
size_t v_i_boxed_3032_; size_t v_stop_boxed_3033_; lean_object* v_res_3034_; 
v_i_boxed_3032_ = lean_unbox_usize(v_i_3029_);
lean_dec(v_i_3029_);
v_stop_boxed_3033_ = lean_unbox_usize(v_stop_3030_);
lean_dec(v_stop_3030_);
v_res_3034_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7(v_as_3028_, v_i_boxed_3032_, v_stop_boxed_3033_, v_b_3031_);
lean_dec_ref(v_as_3028_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__8(lean_object* v_a_3035_, lean_object* v_a_3036_){
_start:
{
if (!lean_is_scalar(v_a_3035_))
{
lean_object* v_head_3038_; lean_object* v_tail_3039_; lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3049_; 
v_head_3038_ = lean_ctor_get(v_a_3035_, 0);
v_tail_3039_ = lean_ctor_get(v_a_3035_, 1);
v_isSharedCheck_3049_ = !lean_is_exclusive(v_a_3035_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3041_ = v_a_3035_;
v_isShared_3042_ = v_isSharedCheck_3049_;
goto v_resetjp_3040_;
}
else
{
lean_inc(v_tail_3039_);
lean_inc(v_head_3038_);
lean_dec(v_a_3035_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3049_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3046_; 
v___x_3043_ = l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(v_head_3038_);
v___x_3044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3043_);
if (v_isShared_3042_ == 0)
{
lean_ctor_set(v___x_3041_, 1, v_a_3036_);
lean_ctor_set(v___x_3041_, 0, v___x_3044_);
v___x_3046_ = v___x_3041_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v___x_3044_);
lean_ctor_set(v_reuseFailAlloc_3048_, 1, v_a_3036_);
v___x_3046_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
v_a_3035_ = v_tail_3039_;
v_a_3036_ = v___x_3046_;
goto _start;
}
}
}
else
{
lean_object* v___x_3037_; 
v___x_3037_ = l_List_reverse___redArg(v_a_3036_);
return v___x_3037_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_findRecArgCandidates_spec__1(size_t v_sz_3050_, size_t v_i_3051_, lean_object* v_bs_3052_){
_start:
{
uint8_t v___x_3053_; 
v___x_3053_ = lean_usize_dec_lt(v_i_3051_, v_sz_3050_);
if (v___x_3053_ == 0)
{
return v_bs_3052_;
}
else
{
lean_object* v_v_3054_; lean_object* v___x_3055_; lean_object* v_bs_x27_3056_; lean_object* v___x_3057_; size_t v___x_3058_; size_t v___x_3059_; lean_object* v___x_3060_; 
v_v_3054_ = lean_array_uget(v_bs_3052_, v_i_3051_);
v___x_3055_ = lean_unsigned_to_nat(0u);
v_bs_x27_3056_ = lean_array_uset(v_bs_3052_, v_i_3051_, v___x_3055_);
v___x_3057_ = l_Lean_Elab_Structural_nonIndicesFirst(v_v_3054_);
lean_dec(v_v_3054_);
v___x_3058_ = ((size_t)1ULL);
v___x_3059_ = lean_usize_add(v_i_3051_, v___x_3058_);
v___x_3060_ = lean_array_uset(v_bs_x27_3056_, v_i_3051_, v___x_3057_);
v_i_3051_ = v___x_3059_;
v_bs_3052_ = v___x_3060_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_findRecArgCandidates_spec__1___boxed(lean_object* v_sz_3062_, lean_object* v_i_3063_, lean_object* v_bs_3064_){
_start:
{
size_t v_sz_boxed_3065_; size_t v_i_boxed_3066_; lean_object* v_res_3067_; 
v_sz_boxed_3065_ = lean_unbox_usize(v_sz_3062_);
lean_dec(v_sz_3062_);
v_i_boxed_3066_ = lean_unbox_usize(v_i_3063_);
lean_dec(v_i_3063_);
v_res_3067_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_findRecArgCandidates_spec__1(v_sz_boxed_3065_, v_i_boxed_3066_, v_bs_3064_);
return v_res_3067_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__0(lean_object* v_xs_3068_, lean_object* v_as_3069_, size_t v_sz_3070_, size_t v_i_3071_, lean_object* v_b_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_){
_start:
{
uint8_t v___x_3078_; 
v___x_3078_ = lean_usize_dec_lt(v_i_3071_, v_sz_3070_);
if (v___x_3078_ == 0)
{
uint8_t v_tag_3079_; 
lean_dec_ref(v_xs_3068_);
v_tag_3079_ = 0;
struct lean_results_1 _res = {v_b_3072_, v_tag_3079_};
return _res;
}
else
{
lean_object* v_snd_3080_; lean_object* v_snd_3081_; lean_object* v_snd_3082_; lean_object* v_snd_3083_; lean_object* v_fst_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3222_; 
v_snd_3080_ = lean_ctor_get(v_b_3072_, 1);
lean_inc(v_snd_3080_);
v_snd_3081_ = lean_ctor_get(v_snd_3080_, 1);
lean_inc(v_snd_3081_);
v_snd_3082_ = lean_ctor_get(v_snd_3081_, 1);
lean_inc(v_snd_3082_);
v_snd_3083_ = lean_ctor_get(v_snd_3082_, 1);
lean_inc(v_snd_3083_);
v_fst_3084_ = lean_ctor_get(v_b_3072_, 0);
v_isSharedCheck_3222_ = !lean_is_exclusive(v_b_3072_);
if (v_isSharedCheck_3222_ == 0)
{
lean_object* v_unused_3223_; 
v_unused_3223_ = lean_ctor_get(v_b_3072_, 1);
lean_dec(v_unused_3223_);
v___x_3086_ = v_b_3072_;
v_isShared_3087_ = v_isSharedCheck_3222_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_fst_3084_);
lean_dec(v_b_3072_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3222_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v_fst_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3220_; 
v_fst_3088_ = lean_ctor_get(v_snd_3080_, 0);
v_isSharedCheck_3220_ = !lean_is_exclusive(v_snd_3080_);
if (v_isSharedCheck_3220_ == 0)
{
lean_object* v_unused_3221_; 
v_unused_3221_ = lean_ctor_get(v_snd_3080_, 1);
lean_dec(v_unused_3221_);
v___x_3090_ = v_snd_3080_;
v_isShared_3091_ = v_isSharedCheck_3220_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_fst_3088_);
lean_dec(v_snd_3080_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3220_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v_fst_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3218_; 
v_fst_3092_ = lean_ctor_get(v_snd_3081_, 0);
v_isSharedCheck_3218_ = !lean_is_exclusive(v_snd_3081_);
if (v_isSharedCheck_3218_ == 0)
{
lean_object* v_unused_3219_; 
v_unused_3219_ = lean_ctor_get(v_snd_3081_, 1);
lean_dec(v_unused_3219_);
v___x_3094_ = v_snd_3081_;
v_isShared_3095_ = v_isSharedCheck_3218_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_fst_3092_);
lean_dec(v_snd_3081_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3218_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v_fst_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3216_; 
v_fst_3096_ = lean_ctor_get(v_snd_3082_, 0);
v_isSharedCheck_3216_ = !lean_is_exclusive(v_snd_3082_);
if (v_isSharedCheck_3216_ == 0)
{
lean_object* v_unused_3217_; 
v_unused_3217_ = lean_ctor_get(v_snd_3082_, 1);
lean_dec(v_unused_3217_);
v___x_3098_ = v_snd_3082_;
v_isShared_3099_ = v_isSharedCheck_3216_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_fst_3096_);
lean_dec(v_snd_3082_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3216_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v_array_3100_; lean_object* v_start_3101_; lean_object* v_stop_3102_; uint8_t v___x_3103_; 
v_array_3100_ = lean_ctor_get(v_snd_3083_, 0);
v_start_3101_ = lean_ctor_get(v_snd_3083_, 1);
v_stop_3102_ = lean_ctor_get(v_snd_3083_, 2);
v___x_3103_ = lean_nat_dec_lt(v_start_3101_, v_stop_3102_);
if (v___x_3103_ == 0)
{
lean_object* v___x_3105_; 
lean_dec_ref(v_xs_3068_);
if (v_isShared_3099_ == 0)
{
v___x_3105_ = v___x_3098_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v_fst_3096_);
lean_ctor_set(v_reuseFailAlloc_3116_, 1, v_snd_3083_);
v___x_3105_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
lean_object* v___x_3107_; 
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 1, v___x_3105_);
v___x_3107_ = v___x_3094_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3115_; 
v_reuseFailAlloc_3115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3115_, 0, v_fst_3092_);
lean_ctor_set(v_reuseFailAlloc_3115_, 1, v___x_3105_);
v___x_3107_ = v_reuseFailAlloc_3115_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
lean_object* v___x_3109_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v___x_3107_);
v___x_3109_ = v___x_3090_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v_fst_3088_);
lean_ctor_set(v_reuseFailAlloc_3114_, 1, v___x_3107_);
v___x_3109_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
lean_object* v___x_3111_; 
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 1, v___x_3109_);
v___x_3111_ = v___x_3086_;
goto v_reusejp_3110_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v_fst_3084_);
lean_ctor_set(v_reuseFailAlloc_3113_, 1, v___x_3109_);
v___x_3111_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3110_;
}
v_reusejp_3110_:
{
uint8_t v_tag_3112_; 
v_tag_3112_ = 0;
struct lean_results_1 _res = {v___x_3111_, v_tag_3112_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3118_; uint8_t v_isShared_3119_; uint8_t v_isSharedCheck_3212_; 
lean_inc(v_stop_3102_);
lean_inc(v_start_3101_);
lean_inc_ref(v_array_3100_);
v_isSharedCheck_3212_ = !lean_is_exclusive(v_snd_3083_);
if (v_isSharedCheck_3212_ == 0)
{
lean_object* v_unused_3213_; lean_object* v_unused_3214_; lean_object* v_unused_3215_; 
v_unused_3213_ = lean_ctor_get(v_snd_3083_, 2);
lean_dec(v_unused_3213_);
v_unused_3214_ = lean_ctor_get(v_snd_3083_, 1);
lean_dec(v_unused_3214_);
v_unused_3215_ = lean_ctor_get(v_snd_3083_, 0);
lean_dec(v_unused_3215_);
v___x_3118_ = v_snd_3083_;
v_isShared_3119_ = v_isSharedCheck_3212_;
goto v_resetjp_3117_;
}
else
{
lean_dec(v_snd_3083_);
v___x_3118_ = lean_box(0);
v_isShared_3119_ = v_isSharedCheck_3212_;
goto v_resetjp_3117_;
}
v_resetjp_3117_:
{
lean_object* v_array_3120_; lean_object* v_start_3121_; lean_object* v_stop_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3127_; 
v_array_3120_ = lean_ctor_get(v_fst_3096_, 0);
v_start_3121_ = lean_ctor_get(v_fst_3096_, 1);
v_stop_3122_ = lean_ctor_get(v_fst_3096_, 2);
v___x_3123_ = lean_array_fget(v_array_3100_, v_start_3101_);
v___x_3124_ = lean_unsigned_to_nat(1u);
v___x_3125_ = lean_nat_add(v_start_3101_, v___x_3124_);
lean_dec(v_start_3101_);
if (v_isShared_3119_ == 0)
{
lean_ctor_set(v___x_3118_, 1, v___x_3125_);
v___x_3127_ = v___x_3118_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v_array_3100_);
lean_ctor_set(v_reuseFailAlloc_3211_, 1, v___x_3125_);
lean_ctor_set(v_reuseFailAlloc_3211_, 2, v_stop_3102_);
v___x_3127_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
uint8_t v___x_3128_; 
v___x_3128_ = lean_nat_dec_lt(v_start_3121_, v_stop_3122_);
if (v___x_3128_ == 0)
{
lean_object* v___x_3130_; 
lean_dec(v___x_3123_);
lean_dec_ref(v_xs_3068_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 1, v___x_3127_);
v___x_3130_ = v___x_3098_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v_fst_3096_);
lean_ctor_set(v_reuseFailAlloc_3141_, 1, v___x_3127_);
v___x_3130_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
lean_object* v___x_3132_; 
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 1, v___x_3130_);
v___x_3132_ = v___x_3094_;
goto v_reusejp_3131_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_fst_3092_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v___x_3130_);
v___x_3132_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3131_;
}
v_reusejp_3131_:
{
lean_object* v___x_3134_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v___x_3132_);
v___x_3134_ = v___x_3090_;
goto v_reusejp_3133_;
}
else
{
lean_object* v_reuseFailAlloc_3139_; 
v_reuseFailAlloc_3139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3139_, 0, v_fst_3088_);
lean_ctor_set(v_reuseFailAlloc_3139_, 1, v___x_3132_);
v___x_3134_ = v_reuseFailAlloc_3139_;
goto v_reusejp_3133_;
}
v_reusejp_3133_:
{
lean_object* v___x_3136_; 
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 1, v___x_3134_);
v___x_3136_ = v___x_3086_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3138_; 
v_reuseFailAlloc_3138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3138_, 0, v_fst_3084_);
lean_ctor_set(v_reuseFailAlloc_3138_, 1, v___x_3134_);
v___x_3136_ = v_reuseFailAlloc_3138_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
uint8_t v_tag_3137_; 
v_tag_3137_ = 0;
struct lean_results_1 _res = {v___x_3136_, v_tag_3137_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3207_; 
lean_inc(v_stop_3122_);
lean_inc(v_start_3121_);
lean_inc_ref(v_array_3120_);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_fst_3096_);
if (v_isSharedCheck_3207_ == 0)
{
lean_object* v_unused_3208_; lean_object* v_unused_3209_; lean_object* v_unused_3210_; 
v_unused_3208_ = lean_ctor_get(v_fst_3096_, 2);
lean_dec(v_unused_3208_);
v_unused_3209_ = lean_ctor_get(v_fst_3096_, 1);
lean_dec(v_unused_3209_);
v_unused_3210_ = lean_ctor_get(v_fst_3096_, 0);
lean_dec(v_unused_3210_);
v___x_3143_ = v_fst_3096_;
v_isShared_3144_ = v_isSharedCheck_3207_;
goto v_resetjp_3142_;
}
else
{
lean_dec(v_fst_3096_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3207_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
lean_object* v_array_3145_; lean_object* v_start_3146_; lean_object* v_stop_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3151_; 
v_array_3145_ = lean_ctor_get(v_fst_3092_, 0);
v_start_3146_ = lean_ctor_get(v_fst_3092_, 1);
v_stop_3147_ = lean_ctor_get(v_fst_3092_, 2);
v___x_3148_ = lean_array_fget(v_array_3120_, v_start_3121_);
v___x_3149_ = lean_nat_add(v_start_3121_, v___x_3124_);
lean_dec(v_start_3121_);
if (v_isShared_3144_ == 0)
{
lean_ctor_set(v___x_3143_, 1, v___x_3149_);
v___x_3151_ = v___x_3143_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_array_3120_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3206_, 2, v_stop_3122_);
v___x_3151_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
uint8_t v___x_3152_; 
v___x_3152_ = lean_nat_dec_lt(v_start_3146_, v_stop_3147_);
if (v___x_3152_ == 0)
{
lean_object* v___x_3154_; 
lean_dec(v___x_3148_);
lean_dec(v___x_3123_);
lean_dec_ref(v_xs_3068_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 1, v___x_3127_);
lean_ctor_set(v___x_3098_, 0, v___x_3151_);
v___x_3154_ = v___x_3098_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v___x_3151_);
lean_ctor_set(v_reuseFailAlloc_3165_, 1, v___x_3127_);
v___x_3154_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
lean_object* v___x_3156_; 
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 1, v___x_3154_);
v___x_3156_ = v___x_3094_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3164_; 
v_reuseFailAlloc_3164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3164_, 0, v_fst_3092_);
lean_ctor_set(v_reuseFailAlloc_3164_, 1, v___x_3154_);
v___x_3156_ = v_reuseFailAlloc_3164_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
lean_object* v___x_3158_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v___x_3156_);
v___x_3158_ = v___x_3090_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3163_; 
v_reuseFailAlloc_3163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3163_, 0, v_fst_3088_);
lean_ctor_set(v_reuseFailAlloc_3163_, 1, v___x_3156_);
v___x_3158_ = v_reuseFailAlloc_3163_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
lean_object* v___x_3160_; 
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 1, v___x_3158_);
v___x_3160_ = v___x_3086_;
goto v_reusejp_3159_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_fst_3084_);
lean_ctor_set(v_reuseFailAlloc_3162_, 1, v___x_3158_);
v___x_3160_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3159_;
}
v_reusejp_3159_:
{
uint8_t v_tag_3161_; 
v_tag_3161_ = 0;
struct lean_results_1 _res = {v___x_3160_, v_tag_3161_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3167_; uint8_t v_isShared_3168_; uint8_t v_isSharedCheck_3202_; 
lean_inc(v_stop_3147_);
lean_inc(v_start_3146_);
lean_inc_ref(v_array_3145_);
lean_del_object(v___x_3086_);
v_isSharedCheck_3202_ = !lean_is_exclusive(v_fst_3092_);
if (v_isSharedCheck_3202_ == 0)
{
lean_object* v_unused_3203_; lean_object* v_unused_3204_; lean_object* v_unused_3205_; 
v_unused_3203_ = lean_ctor_get(v_fst_3092_, 2);
lean_dec(v_unused_3203_);
v_unused_3204_ = lean_ctor_get(v_fst_3092_, 1);
lean_dec(v_unused_3204_);
v_unused_3205_ = lean_ctor_get(v_fst_3092_, 0);
lean_dec(v_unused_3205_);
v___x_3167_ = v_fst_3092_;
v_isShared_3168_ = v_isSharedCheck_3202_;
goto v_resetjp_3166_;
}
else
{
lean_dec(v_fst_3092_);
v___x_3167_ = lean_box(0);
v_isShared_3168_ = v_isSharedCheck_3202_;
goto v_resetjp_3166_;
}
v_resetjp_3166_:
{
lean_object* v_a_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3173_; 
v_a_3169_ = lean_array_uget_borrowed(v_as_3069_, v_i_3071_);
v___x_3170_ = lean_array_fget(v_array_3145_, v_start_3146_);
v___x_3171_ = lean_nat_add(v_start_3146_, v___x_3124_);
lean_dec(v_start_3146_);
if (v_isShared_3168_ == 0)
{
lean_ctor_set(v___x_3167_, 1, v___x_3171_);
v___x_3173_ = v___x_3167_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_array_3145_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v___x_3171_);
lean_ctor_set(v_reuseFailAlloc_3201_, 2, v_stop_3147_);
v___x_3173_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
lean_object* v___y_3174_; uint8_t v___y_3175_; 
lean_inc_ref(v_xs_3068_);
lean_inc(v_a_3169_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_getRecArgInfos(v_a_3169_, v___x_3123_, v_xs_3068_, v___x_3170_, v___x_3148_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_);
v___y_3174_ = _res.v0;
v___y_3175_ = _res.v1;
}
if (v___y_3175_ == 0)
{
lean_object* v_fst_3176_; lean_object* v_snd_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3199_; 
v_fst_3176_ = lean_ctor_get(v___y_3174_, 0);
v_snd_3177_ = lean_ctor_get(v___y_3174_, 1);
v_isSharedCheck_3199_ = !lean_is_exclusive(v___y_3174_);
if (v_isSharedCheck_3199_ == 0)
{
v___x_3179_ = v___y_3174_;
v_isShared_3180_ = v_isSharedCheck_3199_;
goto v_resetjp_3178_;
}
else
{
lean_inc(v_snd_3177_);
lean_inc(v_fst_3176_);
lean_dec(v___y_3174_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3199_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3184_; 
v___x_3181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3181_, 0, v_fst_3084_);
lean_ctor_set(v___x_3181_, 1, v_snd_3177_);
v___x_3182_ = lean_array_push(v_fst_3088_, v_fst_3176_);
if (v_isShared_3180_ == 0)
{
lean_ctor_set(v___x_3179_, 1, v___x_3127_);
lean_ctor_set(v___x_3179_, 0, v___x_3151_);
v___x_3184_ = v___x_3179_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v___x_3151_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v___x_3127_);
v___x_3184_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
lean_object* v___x_3186_; 
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 1, v___x_3184_);
lean_ctor_set(v___x_3098_, 0, v___x_3173_);
v___x_3186_ = v___x_3098_;
goto v_reusejp_3185_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v___x_3173_);
lean_ctor_set(v_reuseFailAlloc_3197_, 1, v___x_3184_);
v___x_3186_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3185_;
}
v_reusejp_3185_:
{
lean_object* v___x_3188_; 
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 1, v___x_3186_);
lean_ctor_set(v___x_3094_, 0, v___x_3182_);
v___x_3188_ = v___x_3094_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v___x_3182_);
lean_ctor_set(v_reuseFailAlloc_3196_, 1, v___x_3186_);
v___x_3188_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
lean_object* v___x_3190_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v___x_3188_);
lean_ctor_set(v___x_3090_, 0, v___x_3181_);
v___x_3190_ = v___x_3090_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3195_; 
v_reuseFailAlloc_3195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3195_, 0, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3195_, 1, v___x_3188_);
v___x_3190_ = v_reuseFailAlloc_3195_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
size_t v___x_3191_; size_t v___x_3192_; 
v___x_3191_ = ((size_t)1ULL);
v___x_3192_ = lean_usize_add(v_i_3071_, v___x_3191_);
v_i_3071_ = v___x_3192_;
v_b_3072_ = v___x_3190_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v_tag_3200_; 
lean_dec_ref(v___x_3173_);
lean_dec_ref(v___x_3151_);
lean_dec_ref(v___x_3127_);
lean_del_object(v___x_3098_);
lean_del_object(v___x_3094_);
lean_del_object(v___x_3090_);
lean_dec(v_fst_3088_);
lean_dec(v_fst_3084_);
lean_dec_ref(v_xs_3068_);
v_tag_3200_ = 1;
struct lean_results_1 _res = {v___y_3174_, v_tag_3200_};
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
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__0___boxed(lean_object* v_xs_3224_, lean_object* v_as_3225_, lean_object* v_sz_3226_, lean_object* v_i_3227_, lean_object* v_b_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_){
_start:
{
size_t v_sz_boxed_3234_; size_t v_i_boxed_3235_; lean_object* v_res_3236_; 
v_sz_boxed_3234_ = lean_unbox_usize(v_sz_3226_);
lean_dec(v_sz_3226_);
v_i_boxed_3235_ = lean_unbox_usize(v_i_3227_);
lean_dec(v_i_3227_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__0(v_xs_3224_, v_as_3225_, v_sz_boxed_3234_, v_i_boxed_3235_, v_b_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_);
v_res_3236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3236_, 0, _res.v0);
}
lean_dec(v___y_3232_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
lean_dec_ref(v_as_3225_);
return v_res_3236_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__6(lean_object* v_a_3237_, lean_object* v_a_3238_){
_start:
{
if (!lean_is_scalar(v_a_3237_))
{
lean_object* v_head_3240_; lean_object* v_tail_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3250_; 
v_head_3240_ = lean_ctor_get(v_a_3237_, 0);
v_tail_3241_ = lean_ctor_get(v_a_3237_, 1);
v_isSharedCheck_3250_ = !lean_is_exclusive(v_a_3237_);
if (v_isSharedCheck_3250_ == 0)
{
v___x_3243_ = v_a_3237_;
v_isShared_3244_ = v_isSharedCheck_3250_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_tail_3241_);
lean_inc(v_head_3240_);
lean_dec(v_a_3237_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3250_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
lean_object* v___x_3245_; lean_object* v___x_3247_; 
v___x_3245_ = l_Lean_Elab_Structural_IndGroupInst_toMessageData(v_head_3240_);
if (v_isShared_3244_ == 0)
{
lean_ctor_set(v___x_3243_, 1, v_a_3238_);
lean_ctor_set(v___x_3243_, 0, v___x_3245_);
v___x_3247_ = v___x_3243_;
goto v_reusejp_3246_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v___x_3245_);
lean_ctor_set(v_reuseFailAlloc_3249_, 1, v_a_3238_);
v___x_3247_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3246_;
}
v_reusejp_3246_:
{
v_a_3237_ = v_tail_3241_;
v_a_3238_ = v___x_3247_;
goto _start;
}
}
}
else
{
lean_object* v___x_3239_; 
v___x_3239_ = l_List_reverse___redArg(v_a_3238_);
return v___x_3239_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3(lean_object* v_as_3251_, lean_object* v_j_3252_){
_start:
{
lean_object* v___x_3253_; uint8_t v___x_3254_; 
v___x_3253_ = lean_array_get_size(v_as_3251_);
v___x_3254_ = lean_nat_dec_lt(v_j_3252_, v___x_3253_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; 
lean_dec(v_j_3252_);
v___x_3255_ = lean_box(0);
return v___x_3255_;
}
else
{
lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3256_ = lean_array_fget_borrowed(v_as_3251_, v_j_3252_);
v___x_3257_ = lean_array_get_size(v___x_3256_);
v___x_3258_ = lean_unsigned_to_nat(0u);
v___x_3259_ = lean_nat_dec_eq(v___x_3257_, v___x_3258_);
if (v___x_3259_ == 0)
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = lean_unsigned_to_nat(1u);
v___x_3261_ = lean_nat_add(v_j_3252_, v___x_3260_);
lean_dec(v_j_3252_);
v_j_3252_ = v___x_3261_;
goto _start;
}
else
{
lean_object* v___x_3263_; 
v___x_3263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3263_, 0, v_j_3252_);
return v___x_3263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3___boxed(lean_object* v_as_3264_, lean_object* v_j_3265_){
_start:
{
lean_object* v_res_3266_; 
v_res_3266_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3(v_as_3264_, v_j_3265_);
lean_dec_ref(v_as_3264_);
return v_res_3266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg(lean_object* v_a_3267_, lean_object* v_as_3268_, size_t v_sz_3269_, size_t v_i_3270_, lean_object* v_b_3271_){
_start:
{
uint8_t v___x_3273_; 
v___x_3273_ = lean_usize_dec_lt(v_i_3270_, v_sz_3269_);
if (v___x_3273_ == 0)
{
uint8_t v_tag_3274_; 
lean_dec_ref(v_a_3267_);
v_tag_3274_ = 0;
struct lean_results_1 _res = {v_b_3271_, v_tag_3274_};
return _res;
}
else
{
lean_object* v_a_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; size_t v___x_3278_; size_t v___x_3279_; 
v_a_3275_ = lean_array_uget_borrowed(v_as_3268_, v_i_3270_);
lean_inc(v_a_3275_);
lean_inc_ref(v_a_3267_);
v___x_3276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3276_, 0, v_a_3267_);
lean_ctor_set(v___x_3276_, 1, v_a_3275_);
v___x_3277_ = lean_array_push(v_b_3271_, v___x_3276_);
v___x_3278_ = ((size_t)1ULL);
v___x_3279_ = lean_usize_add(v_i_3270_, v___x_3278_);
v_i_3270_ = v___x_3279_;
v_b_3271_ = v___x_3277_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg___boxed(lean_object* v_a_3282_, lean_object* v_as_3283_, lean_object* v_sz_3284_, lean_object* v_i_3285_, lean_object* v_b_3286_, lean_object* v___y_3287_){
_start:
{
size_t v_sz_boxed_3288_; size_t v_i_boxed_3289_; lean_object* v_res_3290_; 
v_sz_boxed_3288_ = lean_unbox_usize(v_sz_3284_);
lean_dec(v_sz_3284_);
v_i_boxed_3289_ = lean_unbox_usize(v_i_3285_);
lean_dec(v_i_3285_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg(v_a_3282_, v_as_3283_, v_sz_boxed_3288_, v_i_boxed_3289_, v_b_3286_);
v_res_3290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3290_, 0, _res.v0);
}
lean_dec_ref(v_as_3283_);
return v_res_3290_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2(lean_object* v_a_3291_, lean_object* v_xs_3292_, lean_object* v_as_3293_, size_t v_sz_3294_, size_t v_i_3295_, lean_object* v_b_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_){
_start:
{
uint8_t v___x_3302_; 
v___x_3302_ = lean_usize_dec_lt(v_i_3295_, v_sz_3294_);
if (v___x_3302_ == 0)
{
uint8_t v_tag_3303_; 
lean_dec_ref(v_xs_3292_);
lean_dec_ref(v_a_3291_);
v_tag_3303_ = 0;
struct lean_results_1 _res = {v_b_3296_, v_tag_3303_};
return _res;
}
else
{
lean_object* v_snd_3304_; lean_object* v_fst_3305_; lean_object* v___x_3307_; uint8_t v_isShared_3308_; uint8_t v_isSharedCheck_3342_; 
v_snd_3304_ = lean_ctor_get(v_b_3296_, 1);
v_fst_3305_ = lean_ctor_get(v_b_3296_, 0);
v_isSharedCheck_3342_ = !lean_is_exclusive(v_b_3296_);
if (v_isSharedCheck_3342_ == 0)
{
v___x_3307_ = v_b_3296_;
v_isShared_3308_ = v_isSharedCheck_3342_;
goto v_resetjp_3306_;
}
else
{
lean_inc(v_snd_3304_);
lean_inc(v_fst_3305_);
lean_dec(v_b_3296_);
v___x_3307_ = lean_box(0);
v_isShared_3308_ = v_isSharedCheck_3342_;
goto v_resetjp_3306_;
}
v_resetjp_3306_:
{
lean_object* v_array_3309_; lean_object* v_start_3310_; lean_object* v_stop_3311_; uint8_t v___x_3312_; 
v_array_3309_ = lean_ctor_get(v_snd_3304_, 0);
v_start_3310_ = lean_ctor_get(v_snd_3304_, 1);
v_stop_3311_ = lean_ctor_get(v_snd_3304_, 2);
v___x_3312_ = lean_nat_dec_lt(v_start_3310_, v_stop_3311_);
if (v___x_3312_ == 0)
{
lean_object* v___x_3314_; 
lean_dec_ref(v_xs_3292_);
lean_dec_ref(v_a_3291_);
if (v_isShared_3308_ == 0)
{
v___x_3314_ = v___x_3307_;
goto v_reusejp_3313_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v_fst_3305_);
lean_ctor_set(v_reuseFailAlloc_3316_, 1, v_snd_3304_);
v___x_3314_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3313_;
}
v_reusejp_3313_:
{
uint8_t v_tag_3315_; 
v_tag_3315_ = 0;
struct lean_results_1 _res = {v___x_3314_, v_tag_3315_};
return _res;
}
}
else
{
lean_object* v___x_3318_; uint8_t v_isShared_3319_; uint8_t v_isSharedCheck_3338_; 
lean_inc(v_stop_3311_);
lean_inc(v_start_3310_);
lean_inc_ref(v_array_3309_);
v_isSharedCheck_3338_ = !lean_is_exclusive(v_snd_3304_);
if (v_isSharedCheck_3338_ == 0)
{
lean_object* v_unused_3339_; lean_object* v_unused_3340_; lean_object* v_unused_3341_; 
v_unused_3339_ = lean_ctor_get(v_snd_3304_, 2);
lean_dec(v_unused_3339_);
v_unused_3340_ = lean_ctor_get(v_snd_3304_, 1);
lean_dec(v_unused_3340_);
v_unused_3341_ = lean_ctor_get(v_snd_3304_, 0);
lean_dec(v_unused_3341_);
v___x_3318_ = v_snd_3304_;
v_isShared_3319_ = v_isSharedCheck_3338_;
goto v_resetjp_3317_;
}
else
{
lean_dec(v_snd_3304_);
v___x_3318_ = lean_box(0);
v_isShared_3319_ = v_isSharedCheck_3338_;
goto v_resetjp_3317_;
}
v_resetjp_3317_:
{
lean_object* v_a_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3325_; 
v_a_3320_ = lean_array_uget_borrowed(v_as_3293_, v_i_3295_);
v___x_3321_ = lean_array_fget(v_array_3309_, v_start_3310_);
v___x_3322_ = lean_unsigned_to_nat(1u);
v___x_3323_ = lean_nat_add(v_start_3310_, v___x_3322_);
lean_dec(v_start_3310_);
if (v_isShared_3319_ == 0)
{
lean_ctor_set(v___x_3318_, 1, v___x_3323_);
v___x_3325_ = v___x_3318_;
goto v_reusejp_3324_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v_array_3309_);
lean_ctor_set(v_reuseFailAlloc_3337_, 1, v___x_3323_);
lean_ctor_set(v_reuseFailAlloc_3337_, 2, v_stop_3311_);
v___x_3325_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3324_;
}
v_reusejp_3324_:
{
lean_object* v___y_3326_; uint8_t v___y_3327_; 
lean_inc(v_a_3320_);
lean_inc_ref(v_xs_3292_);
lean_inc_ref(v_a_3291_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_argsInGroup(v_a_3291_, v_xs_3292_, v_a_3320_, v___x_3321_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_);
v___y_3326_ = _res.v0;
v___y_3327_ = _res.v1;
}
lean_dec(v___x_3321_);
if (v___y_3327_ == 0)
{
lean_object* v___x_3328_; lean_object* v___x_3330_; 
v___x_3328_ = lean_array_push(v_fst_3305_, v___y_3326_);
if (v_isShared_3308_ == 0)
{
lean_ctor_set(v___x_3307_, 1, v___x_3325_);
lean_ctor_set(v___x_3307_, 0, v___x_3328_);
v___x_3330_ = v___x_3307_;
goto v_reusejp_3329_;
}
else
{
lean_object* v_reuseFailAlloc_3335_; 
v_reuseFailAlloc_3335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3335_, 0, v___x_3328_);
lean_ctor_set(v_reuseFailAlloc_3335_, 1, v___x_3325_);
v___x_3330_ = v_reuseFailAlloc_3335_;
goto v_reusejp_3329_;
}
v_reusejp_3329_:
{
size_t v___x_3331_; size_t v___x_3332_; 
v___x_3331_ = ((size_t)1ULL);
v___x_3332_ = lean_usize_add(v_i_3295_, v___x_3331_);
v_i_3295_ = v___x_3332_;
v_b_3296_ = v___x_3330_;
goto _start;
}
}
else
{
uint8_t v_tag_3336_; 
lean_dec_ref(v___x_3325_);
lean_del_object(v___x_3307_);
lean_dec(v_fst_3305_);
lean_dec_ref(v_xs_3292_);
lean_dec_ref(v_a_3291_);
v_tag_3336_ = 1;
struct lean_results_1 _res = {v___y_3326_, v_tag_3336_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2___boxed(lean_object* v_a_3343_, lean_object* v_xs_3344_, lean_object* v_as_3345_, lean_object* v_sz_3346_, lean_object* v_i_3347_, lean_object* v_b_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_){
_start:
{
size_t v_sz_boxed_3354_; size_t v_i_boxed_3355_; lean_object* v_res_3356_; 
v_sz_boxed_3354_ = lean_unbox_usize(v_sz_3346_);
lean_dec(v_sz_3346_);
v_i_boxed_3355_ = lean_unbox_usize(v_i_3347_);
lean_dec(v_i_3347_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2(v_a_3343_, v_xs_3344_, v_as_3345_, v_sz_boxed_3354_, v_i_boxed_3355_, v_b_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
v_res_3356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3356_, 0, _res.v0);
}
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec_ref(v_as_3345_);
return v_res_3356_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2(void){
_start:
{
lean_object* v___x_3360_; lean_object* v___x_3361_; 
v___x_3360_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__1));
v___x_3361_ = l_Lean_stringToMessageData(v___x_3360_);
return v___x_3361_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4(void){
_start:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; 
v___x_3363_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__3));
v___x_3364_ = l_Lean_stringToMessageData(v___x_3363_);
return v___x_3364_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6(void){
_start:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3366_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__5));
v___x_3367_ = l_Lean_stringToMessageData(v___x_3366_);
return v___x_3367_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8(void){
_start:
{
lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3369_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__7));
v___x_3370_ = l_Lean_stringToMessageData(v___x_3369_);
return v___x_3370_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10(void){
_start:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; 
v___x_3372_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__9));
v___x_3373_ = l_Lean_stringToMessageData(v___x_3372_);
return v___x_3373_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12(void){
_start:
{
lean_object* v___x_3375_; lean_object* v___x_3376_; 
v___x_3375_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__11));
v___x_3376_ = l_Lean_stringToMessageData(v___x_3375_);
return v___x_3376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5(lean_object* v___x_3377_, lean_object* v_values_3378_, lean_object* v_xs_3379_, lean_object* v_fnNames_3380_, lean_object* v_as_3381_, size_t v_sz_3382_, size_t v_i_3383_, lean_object* v_b_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_){
_start:
{
lean_object* v_a_3391_; uint8_t v___x_3396_; 
v___x_3396_ = lean_usize_dec_lt(v_i_3383_, v_sz_3382_);
if (v___x_3396_ == 0)
{
uint8_t v_tag_3397_; 
lean_dec_ref(v_xs_3379_);
lean_dec_ref(v___x_3377_);
v_tag_3397_ = 0;
struct lean_results_1 _res = {v_b_3384_, v_tag_3397_};
return _res;
}
else
{
lean_object* v_fst_3398_; lean_object* v_snd_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3459_; 
v_fst_3398_ = lean_ctor_get(v_b_3384_, 0);
v_snd_3399_ = lean_ctor_get(v_b_3384_, 1);
v_isSharedCheck_3459_ = !lean_is_exclusive(v_b_3384_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3401_ = v_b_3384_;
v_isShared_3402_ = v_isSharedCheck_3459_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_snd_3399_);
lean_inc(v_fst_3398_);
lean_dec(v_b_3384_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3459_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v___x_3403_; lean_object* v_recArgInfoss_3404_; lean_object* v___x_3405_; lean_object* v_a_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3410_; 
v___x_3403_ = lean_unsigned_to_nat(0u);
v_recArgInfoss_3404_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__0));
v___x_3405_ = lean_box(0);
v_a_3406_ = lean_array_uget_borrowed(v_as_3381_, v_i_3383_);
v___x_3407_ = lean_array_get_size(v___x_3377_);
lean_inc_ref(v___x_3377_);
v___x_3408_ = l_Array_toSubarray___redArg(v___x_3377_, v___x_3403_, v___x_3407_);
if (v_isShared_3402_ == 0)
{
lean_ctor_set(v___x_3401_, 1, v___x_3408_);
lean_ctor_set(v___x_3401_, 0, v_recArgInfoss_3404_);
v___x_3410_ = v___x_3401_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_recArgInfoss_3404_);
lean_ctor_set(v_reuseFailAlloc_3458_, 1, v___x_3408_);
v___x_3410_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
size_t v_sz_3411_; size_t v___x_3412_; lean_object* v___y_3413_; uint8_t v___y_3414_; 
v_sz_3411_ = lean_array_size(v_values_3378_);
v___x_3412_ = ((size_t)0ULL);
lean_inc_ref(v_xs_3379_);
lean_inc(v_a_3406_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2(v_a_3406_, v_xs_3379_, v_values_3378_, v_sz_3411_, v___x_3412_, v___x_3410_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_);
v___y_3413_ = _res.v0;
v___y_3414_ = _res.v1;
}
if (v___y_3414_ == 0)
{
lean_object* v_fst_3415_; lean_object* v___x_3417_; uint8_t v_isShared_3418_; uint8_t v_isSharedCheck_3455_; 
v_fst_3415_ = lean_ctor_get(v___y_3413_, 0);
v_isSharedCheck_3455_ = !lean_is_exclusive(v___y_3413_);
if (v_isSharedCheck_3455_ == 0)
{
lean_object* v_unused_3456_; 
v_unused_3456_ = lean_ctor_get(v___y_3413_, 1);
lean_dec(v_unused_3456_);
v___x_3417_ = v___y_3413_;
v_isShared_3418_ = v_isSharedCheck_3455_;
goto v_resetjp_3416_;
}
else
{
lean_inc(v_fst_3415_);
lean_dec(v___y_3413_);
v___x_3417_ = lean_box(0);
v_isShared_3418_ = v_isSharedCheck_3455_;
goto v_resetjp_3416_;
}
v_resetjp_3416_:
{
lean_object* v___x_3419_; 
v___x_3419_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3(v_fst_3415_, v___x_3403_);
if (lean_obj_tag(v___x_3419_) == 1)
{
lean_object* v_val_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3433_; 
lean_dec(v_fst_3415_);
v_val_3420_ = lean_ctor_get(v___x_3419_, 0);
lean_inc(v_val_3420_);
lean_dec_ref_known(v___x_3419_, 1);
v___x_3421_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2);
lean_inc(v_a_3406_);
v___x_3422_ = l_Lean_Elab_Structural_IndGroupInst_toMessageData(v_a_3406_);
v___x_3423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3421_);
lean_ctor_set(v___x_3423_, 1, v___x_3422_);
v___x_3424_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4);
v___x_3425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3423_);
lean_ctor_set(v___x_3425_, 1, v___x_3424_);
v___x_3426_ = lean_array_get_borrowed(v___x_3405_, v_fnNames_3380_, v_val_3420_);
lean_dec(v_val_3420_);
lean_inc(v___x_3426_);
v___x_3427_ = l_Lean_MessageData_ofName(v___x_3426_);
v___x_3428_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3425_);
lean_ctor_set(v___x_3428_, 1, v___x_3427_);
v___x_3429_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6);
v___x_3430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3428_);
lean_ctor_set(v___x_3430_, 1, v___x_3429_);
v___x_3431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3431_, 0, v_fst_3398_);
lean_ctor_set(v___x_3431_, 1, v___x_3430_);
if (v_isShared_3418_ == 0)
{
lean_ctor_set(v___x_3417_, 1, v_snd_3399_);
lean_ctor_set(v___x_3417_, 0, v___x_3431_);
v___x_3433_ = v___x_3417_;
goto v_reusejp_3432_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v___x_3431_);
lean_ctor_set(v_reuseFailAlloc_3434_, 1, v_snd_3399_);
v___x_3433_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3432_;
}
v_reusejp_3432_:
{
v_a_3391_ = v___x_3433_;
goto v___jp_3390_;
}
}
else
{
lean_object* v___x_3435_; 
lean_dec(v___x_3419_);
v___x_3435_ = l_Lean_Elab_Structural_allCombinations___redArg(v_fst_3415_);
lean_dec(v_fst_3415_);
if (lean_obj_tag(v___x_3435_) == 1)
{
lean_object* v_val_3436_; size_t v_sz_3437_; lean_object* v___y_3438_; uint8_t v___y_3439_; 
v_val_3436_ = lean_ctor_get(v___x_3435_, 0);
lean_inc(v_val_3436_);
lean_dec_ref_known(v___x_3435_, 1);
v_sz_3437_ = lean_array_size(v_val_3436_);
lean_inc(v_a_3406_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg(v_a_3406_, v_val_3436_, v_sz_3437_, v___x_3412_, v_snd_3399_);
v___y_3438_ = _res.v0;
v___y_3439_ = _res.v1;
}
lean_dec(v_val_3436_);
if (v___y_3439_ == 0)
{
lean_object* v___x_3441_; 
if (v_isShared_3418_ == 0)
{
lean_ctor_set(v___x_3417_, 1, v___y_3438_);
lean_ctor_set(v___x_3417_, 0, v_fst_3398_);
v___x_3441_ = v___x_3417_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v_fst_3398_);
lean_ctor_set(v_reuseFailAlloc_3442_, 1, v___y_3438_);
v___x_3441_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
v_a_3391_ = v___x_3441_;
goto v___jp_3390_;
}
}
else
{
uint8_t v_tag_3443_; 
lean_del_object(v___x_3417_);
lean_dec(v_fst_3398_);
lean_dec_ref(v_xs_3379_);
lean_dec_ref(v___x_3377_);
v_tag_3443_ = 1;
struct lean_results_1 _res = {v___y_3438_, v_tag_3443_};
return _res;
}
}
else
{
lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3453_; 
lean_dec(v___x_3435_);
v___x_3444_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8);
lean_inc(v_a_3406_);
v___x_3445_ = l_Lean_Elab_Structural_IndGroupInst_toMessageData(v_a_3406_);
v___x_3446_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3446_, 0, v___x_3444_);
lean_ctor_set(v___x_3446_, 1, v___x_3445_);
v___x_3447_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10);
v___x_3448_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3448_, 0, v___x_3446_);
lean_ctor_set(v___x_3448_, 1, v___x_3447_);
v___x_3449_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3449_, 0, v_fst_3398_);
lean_ctor_set(v___x_3449_, 1, v___x_3448_);
v___x_3450_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12);
v___x_3451_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3449_);
lean_ctor_set(v___x_3451_, 1, v___x_3450_);
if (v_isShared_3418_ == 0)
{
lean_ctor_set(v___x_3417_, 1, v_snd_3399_);
lean_ctor_set(v___x_3417_, 0, v___x_3451_);
v___x_3453_ = v___x_3417_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v___x_3451_);
lean_ctor_set(v_reuseFailAlloc_3454_, 1, v_snd_3399_);
v___x_3453_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
v_a_3391_ = v___x_3453_;
goto v___jp_3390_;
}
}
}
}
}
else
{
uint8_t v_tag_3457_; 
lean_dec(v_snd_3399_);
lean_dec(v_fst_3398_);
lean_dec_ref(v_xs_3379_);
lean_dec_ref(v___x_3377_);
v_tag_3457_ = 1;
struct lean_results_1 _res = {v___y_3413_, v_tag_3457_};
return _res;
}
}
}
}
v___jp_3390_:
{
size_t v___x_3392_; size_t v___x_3393_; 
v___x_3392_ = ((size_t)1ULL);
v___x_3393_ = lean_usize_add(v_i_3383_, v___x_3392_);
v_i_3383_ = v___x_3393_;
v_b_3384_ = v_a_3391_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___boxed(lean_object* v___x_3460_, lean_object* v_values_3461_, lean_object* v_xs_3462_, lean_object* v_fnNames_3463_, lean_object* v_as_3464_, lean_object* v_sz_3465_, lean_object* v_i_3466_, lean_object* v_b_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_){
_start:
{
size_t v_sz_boxed_3473_; size_t v_i_boxed_3474_; lean_object* v_res_3475_; 
v_sz_boxed_3473_ = lean_unbox_usize(v_sz_3465_);
lean_dec(v_sz_3465_);
v_i_boxed_3474_ = lean_unbox_usize(v_i_3466_);
lean_dec(v_i_3466_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5(v___x_3460_, v_values_3461_, v_xs_3462_, v_fnNames_3463_, v_as_3464_, v_sz_boxed_3473_, v_i_boxed_3474_, v_b_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_);
v_res_3475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3475_, 0, _res.v0);
}
lean_dec(v___y_3471_);
lean_dec_ref(v___y_3470_);
lean_dec(v___y_3469_);
lean_dec_ref(v___y_3468_);
lean_dec_ref(v_as_3464_);
lean_dec_ref(v_fnNames_3463_);
lean_dec_ref(v_values_3461_);
return v_res_3475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5(lean_object* v_xs_3476_, lean_object* v___x_3477_, lean_object* v_values_3478_, lean_object* v_fnNames_3479_, lean_object* v_as_3480_, size_t v_sz_3481_, size_t v_i_3482_, lean_object* v_b_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_a_3490_; uint8_t v___x_3495_; 
v___x_3495_ = lean_usize_dec_lt(v_i_3482_, v_sz_3481_);
if (v___x_3495_ == 0)
{
uint8_t v_tag_3496_; 
lean_dec_ref(v___x_3477_);
lean_dec_ref(v_xs_3476_);
v_tag_3496_ = 0;
struct lean_results_1 _res = {v_b_3483_, v_tag_3496_};
return _res;
}
else
{
lean_object* v_fst_3497_; lean_object* v_snd_3498_; lean_object* v___x_3500_; uint8_t v_isShared_3501_; uint8_t v_isSharedCheck_3558_; 
v_fst_3497_ = lean_ctor_get(v_b_3483_, 0);
v_snd_3498_ = lean_ctor_get(v_b_3483_, 1);
v_isSharedCheck_3558_ = !lean_is_exclusive(v_b_3483_);
if (v_isSharedCheck_3558_ == 0)
{
v___x_3500_ = v_b_3483_;
v_isShared_3501_ = v_isSharedCheck_3558_;
goto v_resetjp_3499_;
}
else
{
lean_inc(v_snd_3498_);
lean_inc(v_fst_3497_);
lean_dec(v_b_3483_);
v___x_3500_ = lean_box(0);
v_isShared_3501_ = v_isSharedCheck_3558_;
goto v_resetjp_3499_;
}
v_resetjp_3499_:
{
lean_object* v___x_3502_; lean_object* v_recArgInfoss_3503_; lean_object* v___x_3504_; lean_object* v_a_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3509_; 
v___x_3502_ = lean_unsigned_to_nat(0u);
v_recArgInfoss_3503_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__0));
v___x_3504_ = lean_box(0);
v_a_3505_ = lean_array_uget_borrowed(v_as_3480_, v_i_3482_);
v___x_3506_ = lean_array_get_size(v___x_3477_);
lean_inc_ref(v___x_3477_);
v___x_3507_ = l_Array_toSubarray___redArg(v___x_3477_, v___x_3502_, v___x_3506_);
if (v_isShared_3501_ == 0)
{
lean_ctor_set(v___x_3500_, 1, v___x_3507_);
lean_ctor_set(v___x_3500_, 0, v_recArgInfoss_3503_);
v___x_3509_ = v___x_3500_;
goto v_reusejp_3508_;
}
else
{
lean_object* v_reuseFailAlloc_3557_; 
v_reuseFailAlloc_3557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3557_, 0, v_recArgInfoss_3503_);
lean_ctor_set(v_reuseFailAlloc_3557_, 1, v___x_3507_);
v___x_3509_ = v_reuseFailAlloc_3557_;
goto v_reusejp_3508_;
}
v_reusejp_3508_:
{
size_t v_sz_3510_; size_t v___x_3511_; lean_object* v___y_3512_; uint8_t v___y_3513_; 
v_sz_3510_ = lean_array_size(v_values_3478_);
v___x_3511_ = ((size_t)0ULL);
lean_inc_ref(v_xs_3476_);
lean_inc(v_a_3505_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__2(v_a_3505_, v_xs_3476_, v_values_3478_, v_sz_3510_, v___x_3511_, v___x_3509_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_);
v___y_3512_ = _res.v0;
v___y_3513_ = _res.v1;
}
if (v___y_3513_ == 0)
{
lean_object* v_fst_3514_; lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3554_; 
v_fst_3514_ = lean_ctor_get(v___y_3512_, 0);
v_isSharedCheck_3554_ = !lean_is_exclusive(v___y_3512_);
if (v_isSharedCheck_3554_ == 0)
{
lean_object* v_unused_3555_; 
v_unused_3555_ = lean_ctor_get(v___y_3512_, 1);
lean_dec(v_unused_3555_);
v___x_3516_ = v___y_3512_;
v_isShared_3517_ = v_isSharedCheck_3554_;
goto v_resetjp_3515_;
}
else
{
lean_inc(v_fst_3514_);
lean_dec(v___y_3512_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3554_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v___x_3518_; 
v___x_3518_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__3(v_fst_3514_, v___x_3502_);
if (lean_obj_tag(v___x_3518_) == 1)
{
lean_object* v_val_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3532_; 
lean_dec(v_fst_3514_);
v_val_3519_ = lean_ctor_get(v___x_3518_, 0);
lean_inc(v_val_3519_);
lean_dec_ref_known(v___x_3518_, 1);
v___x_3520_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__2);
lean_inc(v_a_3505_);
v___x_3521_ = l_Lean_Elab_Structural_IndGroupInst_toMessageData(v_a_3505_);
v___x_3522_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3522_, 0, v___x_3520_);
lean_ctor_set(v___x_3522_, 1, v___x_3521_);
v___x_3523_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__4);
v___x_3524_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3524_, 0, v___x_3522_);
lean_ctor_set(v___x_3524_, 1, v___x_3523_);
v___x_3525_ = lean_array_get_borrowed(v___x_3504_, v_fnNames_3479_, v_val_3519_);
lean_dec(v_val_3519_);
lean_inc(v___x_3525_);
v___x_3526_ = l_Lean_MessageData_ofName(v___x_3525_);
v___x_3527_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3527_, 0, v___x_3524_);
lean_ctor_set(v___x_3527_, 1, v___x_3526_);
v___x_3528_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__6);
v___x_3529_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3529_, 0, v___x_3527_);
lean_ctor_set(v___x_3529_, 1, v___x_3528_);
v___x_3530_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3530_, 0, v_fst_3497_);
lean_ctor_set(v___x_3530_, 1, v___x_3529_);
if (v_isShared_3517_ == 0)
{
lean_ctor_set(v___x_3516_, 1, v_snd_3498_);
lean_ctor_set(v___x_3516_, 0, v___x_3530_);
v___x_3532_ = v___x_3516_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v___x_3530_);
lean_ctor_set(v_reuseFailAlloc_3533_, 1, v_snd_3498_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
v_a_3490_ = v___x_3532_;
goto v___jp_3489_;
}
}
else
{
lean_object* v___x_3534_; 
lean_dec(v___x_3518_);
v___x_3534_ = l_Lean_Elab_Structural_allCombinations___redArg(v_fst_3514_);
lean_dec(v_fst_3514_);
if (lean_obj_tag(v___x_3534_) == 1)
{
lean_object* v_val_3535_; size_t v_sz_3536_; lean_object* v___y_3537_; uint8_t v___y_3538_; 
v_val_3535_ = lean_ctor_get(v___x_3534_, 0);
lean_inc(v_val_3535_);
lean_dec_ref_known(v___x_3534_, 1);
v_sz_3536_ = lean_array_size(v_val_3535_);
lean_inc(v_a_3505_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg(v_a_3505_, v_val_3535_, v_sz_3536_, v___x_3511_, v_snd_3498_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
lean_dec(v_val_3535_);
if (v___y_3538_ == 0)
{
lean_object* v___x_3540_; 
if (v_isShared_3517_ == 0)
{
lean_ctor_set(v___x_3516_, 1, v___y_3537_);
lean_ctor_set(v___x_3516_, 0, v_fst_3497_);
v___x_3540_ = v___x_3516_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v_fst_3497_);
lean_ctor_set(v_reuseFailAlloc_3541_, 1, v___y_3537_);
v___x_3540_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
v_a_3490_ = v___x_3540_;
goto v___jp_3489_;
}
}
else
{
uint8_t v_tag_3542_; 
lean_del_object(v___x_3516_);
lean_dec(v_fst_3497_);
lean_dec_ref(v___x_3477_);
lean_dec_ref(v_xs_3476_);
v_tag_3542_ = 1;
struct lean_results_1 _res = {v___y_3537_, v_tag_3542_};
return _res;
}
}
else
{
lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3552_; 
lean_dec(v___x_3534_);
v___x_3543_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__8);
lean_inc(v_a_3505_);
v___x_3544_ = l_Lean_Elab_Structural_IndGroupInst_toMessageData(v_a_3505_);
v___x_3545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3543_);
lean_ctor_set(v___x_3545_, 1, v___x_3544_);
v___x_3546_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__10);
v___x_3547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3547_, 0, v___x_3545_);
lean_ctor_set(v___x_3547_, 1, v___x_3546_);
v___x_3548_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3548_, 0, v_fst_3497_);
lean_ctor_set(v___x_3548_, 1, v___x_3547_);
v___x_3549_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5___closed__12);
v___x_3550_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3550_, 0, v___x_3548_);
lean_ctor_set(v___x_3550_, 1, v___x_3549_);
if (v_isShared_3517_ == 0)
{
lean_ctor_set(v___x_3516_, 1, v_snd_3498_);
lean_ctor_set(v___x_3516_, 0, v___x_3550_);
v___x_3552_ = v___x_3516_;
goto v_reusejp_3551_;
}
else
{
lean_object* v_reuseFailAlloc_3553_; 
v_reuseFailAlloc_3553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3553_, 0, v___x_3550_);
lean_ctor_set(v_reuseFailAlloc_3553_, 1, v_snd_3498_);
v___x_3552_ = v_reuseFailAlloc_3553_;
goto v_reusejp_3551_;
}
v_reusejp_3551_:
{
v_a_3490_ = v___x_3552_;
goto v___jp_3489_;
}
}
}
}
}
else
{
uint8_t v_tag_3556_; 
lean_dec(v_snd_3498_);
lean_dec(v_fst_3497_);
lean_dec_ref(v___x_3477_);
lean_dec_ref(v_xs_3476_);
v_tag_3556_ = 1;
struct lean_results_1 _res = {v___y_3512_, v_tag_3556_};
return _res;
}
}
}
}
v___jp_3489_:
{
size_t v___x_3491_; size_t v___x_3492_; 
v___x_3491_ = ((size_t)1ULL);
v___x_3492_ = lean_usize_add(v_i_3482_, v___x_3491_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5_spec__5(v___x_3477_, v_values_3478_, v_xs_3476_, v_fnNames_3479_, v_as_3480_, v_sz_3481_, v___x_3492_, v_a_3490_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5___boxed(lean_object* v_xs_3559_, lean_object* v___x_3560_, lean_object* v_values_3561_, lean_object* v_fnNames_3562_, lean_object* v_as_3563_, lean_object* v_sz_3564_, lean_object* v_i_3565_, lean_object* v_b_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_){
_start:
{
size_t v_sz_boxed_3572_; size_t v_i_boxed_3573_; lean_object* v_res_3574_; 
v_sz_boxed_3572_ = lean_unbox_usize(v_sz_3564_);
lean_dec(v_sz_3564_);
v_i_boxed_3573_ = lean_unbox_usize(v_i_3565_);
lean_dec(v_i_3565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5(v_xs_3559_, v___x_3560_, v_values_3561_, v_fnNames_3562_, v_as_3563_, v_sz_boxed_3572_, v_i_boxed_3573_, v_b_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_);
v_res_3574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3574_, 0, _res.v0);
}
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec(v___y_3568_);
lean_dec_ref(v___y_3567_);
lean_dec_ref(v_as_3563_);
lean_dec_ref(v_fnNames_3562_);
lean_dec_ref(v_values_3561_);
return v_res_3574_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_findRecArgCandidates___closed__5(void){
_start:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; 
v___x_3583_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__4));
v___x_3584_ = l_Lean_stringToMessageData(v___x_3583_);
return v___x_3584_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_findRecArgCandidates___closed__8(void){
_start:
{
lean_object* v___x_3588_; lean_object* v___x_3589_; 
v___x_3588_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__7));
v___x_3589_ = l_Lean_stringToMessageData(v___x_3588_);
return v___x_3589_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_findRecArgCandidates(lean_object* v_fnNames_3592_, lean_object* v_fixedParamPerms_3593_, lean_object* v_xs_3594_, lean_object* v_values_3595_, lean_object* v_termMeasure_x3fs_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_){
_start:
{
lean_object* v___x_3602_; lean_object* v_candidates_3603_; lean_object* v___x_3604_; lean_object* v_perms_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v_report_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; size_t v_sz_3616_; size_t v___x_3617_; lean_object* v___y_3618_; uint8_t v___y_3619_; 
v___x_3602_ = lean_unsigned_to_nat(0u);
v_candidates_3603_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__0));
v___x_3604_ = lean_array_get_size(v_values_3595_);
v_perms_3605_ = lean_ctor_get(v_fixedParamPerms_3593_, 1);
lean_inc_ref(v_perms_3605_);
lean_dec_ref(v_fixedParamPerms_3593_);
lean_inc_ref(v_values_3595_);
v___x_3606_ = l_Array_toSubarray___redArg(v_values_3595_, v___x_3602_, v___x_3604_);
v___x_3607_ = lean_array_get_size(v_termMeasure_x3fs_3596_);
v_report_3608_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__3);
v___x_3609_ = l_Array_toSubarray___redArg(v_termMeasure_x3fs_3596_, v___x_3602_, v___x_3607_);
v___x_3610_ = lean_array_get_size(v_perms_3605_);
v___x_3611_ = l_Array_toSubarray___redArg(v_perms_3605_, v___x_3602_, v___x_3610_);
v___x_3612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3612_, 0, v___x_3609_);
lean_ctor_set(v___x_3612_, 1, v___x_3611_);
v___x_3613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3606_);
lean_ctor_set(v___x_3613_, 1, v___x_3612_);
v___x_3614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3614_, 0, v_candidates_3603_);
lean_ctor_set(v___x_3614_, 1, v___x_3613_);
v___x_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3615_, 0, v_report_3608_);
lean_ctor_set(v___x_3615_, 1, v___x_3614_);
v_sz_3616_ = lean_array_size(v_fnNames_3592_);
v___x_3617_ = ((size_t)0ULL);
lean_inc_ref(v_xs_3594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__0(v_xs_3594_, v_fnNames_3592_, v_sz_3616_, v___x_3617_, v___x_3615_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_);
v___y_3618_ = _res.v0;
v___y_3619_ = _res.v1;
}
if (v___y_3619_ == 0)
{
lean_object* v_snd_3620_; lean_object* v_toCold_3621_; lean_object* v_options_3622_; lean_object* v_fst_3623_; lean_object* v___x_3625_; uint8_t v_isShared_3626_; uint8_t v_isSharedCheck_3728_; 
v_snd_3620_ = lean_ctor_get(v___y_3618_, 1);
lean_inc(v_snd_3620_);
v_toCold_3621_ = lean_ctor_get(v_a_3599_, 0);
v_options_3622_ = lean_ctor_get(v_toCold_3621_, 2);
v_fst_3623_ = lean_ctor_get(v___y_3618_, 0);
v_isSharedCheck_3728_ = !lean_is_exclusive(v___y_3618_);
if (v_isSharedCheck_3728_ == 0)
{
lean_object* v_unused_3729_; 
v_unused_3729_ = lean_ctor_get(v___y_3618_, 1);
lean_dec(v_unused_3729_);
v___x_3625_ = v___y_3618_;
v_isShared_3626_ = v_isSharedCheck_3728_;
goto v_resetjp_3624_;
}
else
{
lean_inc(v_fst_3623_);
lean_dec(v___y_3618_);
v___x_3625_ = lean_box(0);
v_isShared_3626_ = v_isSharedCheck_3728_;
goto v_resetjp_3624_;
}
v_resetjp_3624_:
{
lean_object* v_fst_3627_; lean_object* v___x_3629_; uint8_t v_isShared_3630_; uint8_t v_isSharedCheck_3726_; 
v_fst_3627_ = lean_ctor_get(v_snd_3620_, 0);
v_isSharedCheck_3726_ = !lean_is_exclusive(v_snd_3620_);
if (v_isSharedCheck_3726_ == 0)
{
lean_object* v_unused_3727_; 
v_unused_3727_ = lean_ctor_get(v_snd_3620_, 1);
lean_dec(v_unused_3727_);
v___x_3629_ = v_snd_3620_;
v_isShared_3630_ = v_isSharedCheck_3726_;
goto v_resetjp_3628_;
}
else
{
lean_inc(v_fst_3627_);
lean_dec(v_snd_3620_);
v___x_3629_ = lean_box(0);
v_isShared_3630_ = v_isSharedCheck_3726_;
goto v_resetjp_3628_;
}
v_resetjp_3628_:
{
lean_object* v_inheritedTraceOptions_3631_; uint8_t v_hasTrace_3632_; size_t v_sz_3633_; lean_object* v___x_3634_; lean_object* v___y_3636_; lean_object* v_report_3637_; lean_object* v___y_3638_; lean_object* v___y_3639_; lean_object* v___y_3640_; lean_object* v___y_3641_; lean_object* v___y_3660_; lean_object* v___y_3661_; lean_object* v___y_3662_; lean_object* v___y_3663_; lean_object* v___y_3664_; lean_object* v___x_3671_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v___y_3675_; lean_object* v___y_3676_; lean_object* v___y_3677_; lean_object* v___y_3697_; lean_object* v___y_3698_; lean_object* v___y_3699_; lean_object* v___y_3700_; 
v_inheritedTraceOptions_3631_ = lean_ctor_get(v_toCold_3621_, 11);
v_hasTrace_3632_ = lean_ctor_get_uint8(v_options_3622_, sizeof(void*)*1);
v_sz_3633_ = lean_array_size(v_fst_3627_);
v___x_3634_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_findRecArgCandidates_spec__1(v_sz_3633_, v___x_3617_, v_fst_3627_);
v___x_3671_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9));
if (v_hasTrace_3632_ == 0)
{
v___y_3697_ = v_a_3597_;
v___y_3698_ = v_a_3598_;
v___y_3699_ = v_a_3599_;
v___y_3700_ = v_a_3600_;
goto v___jp_3696_;
}
else
{
lean_object* v___x_3706_; uint8_t v___x_3707_; 
v___x_3706_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12);
v___x_3707_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3631_, v_options_3622_, v___x_3706_);
if (v___x_3707_ == 0)
{
v___y_3697_ = v_a_3597_;
v___y_3698_ = v_a_3598_;
v___y_3699_ = v_a_3599_;
v___y_3700_ = v_a_3600_;
goto v___jp_3696_;
}
else
{
lean_object* v___x_3708_; lean_object* v___y_3710_; lean_object* v___x_3721_; lean_object* v___x_3722_; uint8_t v___x_3723_; 
v___x_3708_ = lean_obj_once(&l_Lean_Elab_Structural_findRecArgCandidates___closed__8, &l_Lean_Elab_Structural_findRecArgCandidates___closed__8_once, _init_l_Lean_Elab_Structural_findRecArgCandidates___closed__8);
v___x_3721_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__6));
v___x_3722_ = lean_array_get_size(v___x_3634_);
v___x_3723_ = lean_nat_dec_lt(v___x_3602_, v___x_3722_);
if (v___x_3723_ == 0)
{
v___y_3710_ = v___x_3721_;
goto v___jp_3709_;
}
else
{
size_t v___x_3724_; lean_object* v___x_3725_; 
v___x_3724_ = lean_usize_of_nat(v___x_3722_);
v___x_3725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7(v___x_3634_, v___x_3617_, v___x_3724_, v___x_3721_);
v___y_3710_ = v___x_3725_;
goto v___jp_3709_;
}
v___jp_3709_:
{
lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___y_3718_; uint8_t v___y_3719_; 
v___x_3711_ = lean_array_to_list(v___y_3710_);
v___x_3712_ = lean_box(0);
v___x_3713_ = l_List_mapTR_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__8(v___x_3711_, v___x_3712_);
v___x_3714_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__9));
v___x_3715_ = l_Lean_MessageData_joinSep(v___x_3713_, v___x_3714_);
v___x_3716_ = l_Lean_indentD(v___x_3715_);
v___x_3717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3717_, 0, v___x_3708_);
lean_ctor_set(v___x_3717_, 1, v___x_3716_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(v___x_3671_, v___x_3717_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_);
v___y_3718_ = _res.v0;
v___y_3719_ = _res.v1;
}
if (v___y_3719_ == 0)
{
lean_dec(v___y_3718_);
v___y_3697_ = v_a_3597_;
v___y_3698_ = v_a_3598_;
v___y_3699_ = v_a_3599_;
v___y_3700_ = v_a_3600_;
goto v___jp_3696_;
}
else
{
uint8_t v_tag_3720_; 
lean_dec_ref(v___x_3634_);
lean_del_object(v___x_3629_);
lean_del_object(v___x_3625_);
lean_dec(v_fst_3623_);
lean_dec_ref(v_values_3595_);
lean_dec_ref(v_xs_3594_);
v_tag_3720_ = 1;
struct lean_results_1 _res = {v___y_3718_, v_tag_3720_};
return _res;
}
}
}
}
v___jp_3635_:
{
lean_object* v___x_3643_; 
if (v_isShared_3630_ == 0)
{
lean_ctor_set(v___x_3629_, 1, v_candidates_3603_);
lean_ctor_set(v___x_3629_, 0, v_report_3637_);
v___x_3643_ = v___x_3629_;
goto v_reusejp_3642_;
}
else
{
lean_object* v_reuseFailAlloc_3658_; 
v_reuseFailAlloc_3658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3658_, 0, v_report_3637_);
lean_ctor_set(v_reuseFailAlloc_3658_, 1, v_candidates_3603_);
v___x_3643_ = v_reuseFailAlloc_3658_;
goto v_reusejp_3642_;
}
v_reusejp_3642_:
{
size_t v_sz_3644_; lean_object* v___y_3645_; uint8_t v___y_3646_; 
v_sz_3644_ = lean_array_size(v___y_3636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__5(v_xs_3594_, v___x_3634_, v_values_3595_, v_fnNames_3592_, v___y_3636_, v_sz_3644_, v___x_3617_, v___x_3643_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_);
v___y_3645_ = _res.v0;
v___y_3646_ = _res.v1;
}
lean_dec_ref(v___y_3636_);
lean_dec_ref(v_values_3595_);
if (v___y_3646_ == 0)
{
lean_object* v_fst_3647_; lean_object* v_snd_3648_; lean_object* v___x_3650_; uint8_t v_isShared_3651_; uint8_t v_isSharedCheck_3656_; 
v_fst_3647_ = lean_ctor_get(v___y_3645_, 0);
v_snd_3648_ = lean_ctor_get(v___y_3645_, 1);
v_isSharedCheck_3656_ = !lean_is_exclusive(v___y_3645_);
if (v_isSharedCheck_3656_ == 0)
{
v___x_3650_ = v___y_3645_;
v_isShared_3651_ = v_isSharedCheck_3656_;
goto v_resetjp_3649_;
}
else
{
lean_inc(v_snd_3648_);
lean_inc(v_fst_3647_);
lean_dec(v___y_3645_);
v___x_3650_ = lean_box(0);
v_isShared_3651_ = v_isSharedCheck_3656_;
goto v_resetjp_3649_;
}
v_resetjp_3649_:
{
lean_object* v___x_3653_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 1, v_fst_3647_);
lean_ctor_set(v___x_3650_, 0, v_snd_3648_);
v___x_3653_ = v___x_3650_;
goto v_reusejp_3652_;
}
else
{
lean_object* v_reuseFailAlloc_3655_; 
v_reuseFailAlloc_3655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3655_, 0, v_snd_3648_);
lean_ctor_set(v_reuseFailAlloc_3655_, 1, v_fst_3647_);
v___x_3653_ = v_reuseFailAlloc_3655_;
goto v_reusejp_3652_;
}
v_reusejp_3652_:
{
uint8_t v_tag_3654_; 
v_tag_3654_ = 0;
struct lean_results_1 _res = {v___x_3653_, v_tag_3654_};
return _res;
}
}
}
else
{
uint8_t v_tag_3657_; 
v_tag_3657_ = 1;
struct lean_results_1 _res = {v___y_3645_, v_tag_3657_};
return _res;
}
}
}
v___jp_3659_:
{
lean_object* v___x_3665_; uint8_t v___x_3666_; 
v___x_3665_ = lean_array_get_size(v___y_3660_);
v___x_3666_ = lean_nat_dec_eq(v___x_3665_, v___x_3602_);
if (v___x_3666_ == 0)
{
lean_del_object(v___x_3625_);
v___y_3636_ = v___y_3660_;
v_report_3637_ = v_fst_3623_;
v___y_3638_ = v___y_3661_;
v___y_3639_ = v___y_3662_;
v___y_3640_ = v___y_3663_;
v___y_3641_ = v___y_3664_;
goto v___jp_3635_;
}
else
{
lean_object* v___x_3667_; lean_object* v___x_3669_; 
v___x_3667_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__3));
if (v_isShared_3626_ == 0)
{
lean_ctor_set_tag(v___x_3625_, 8);
lean_ctor_set(v___x_3625_, 1, v___x_3667_);
v___x_3669_ = v___x_3625_;
goto v_reusejp_3668_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_fst_3623_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v___x_3667_);
v___x_3669_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3668_;
}
v_reusejp_3668_:
{
v___y_3636_ = v___y_3660_;
v_report_3637_ = v___x_3669_;
v___y_3638_ = v___y_3661_;
v___y_3639_ = v___y_3662_;
v___y_3640_ = v___y_3663_;
v___y_3641_ = v___y_3664_;
goto v___jp_3635_;
}
}
}
v___jp_3672_:
{
lean_object* v___y_3678_; uint8_t v___y_3679_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_inductiveGroups(v___y_3677_, v___y_3675_, v___y_3676_, v___y_3674_, v___y_3673_);
v___y_3678_ = _res.v0;
v___y_3679_ = _res.v1;
}
if (v___y_3679_ == 0)
{
lean_object* v_toCold_3680_; lean_object* v_options_3681_; uint8_t v_hasTrace_3682_; 
v_toCold_3680_ = lean_ctor_get(v___y_3674_, 0);
v_options_3681_ = lean_ctor_get(v_toCold_3680_, 2);
v_hasTrace_3682_ = lean_ctor_get_uint8(v_options_3681_, sizeof(void*)*1);
if (v_hasTrace_3682_ == 0)
{
v___y_3660_ = v___y_3678_;
v___y_3661_ = v___y_3675_;
v___y_3662_ = v___y_3676_;
v___y_3663_ = v___y_3674_;
v___y_3664_ = v___y_3673_;
goto v___jp_3659_;
}
else
{
lean_object* v_inheritedTraceOptions_3683_; lean_object* v___x_3684_; uint8_t v___x_3685_; 
v_inheritedTraceOptions_3683_ = lean_ctor_get(v_toCold_3680_, 11);
v___x_3684_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12);
v___x_3685_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3683_, v_options_3681_, v___x_3684_);
if (v___x_3685_ == 0)
{
v___y_3660_ = v___y_3678_;
v___y_3661_ = v___y_3675_;
v___y_3662_ = v___y_3676_;
v___y_3663_ = v___y_3674_;
v___y_3664_ = v___y_3673_;
goto v___jp_3659_;
}
else
{
lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___y_3692_; uint8_t v___y_3693_; 
v___x_3686_ = lean_obj_once(&l_Lean_Elab_Structural_findRecArgCandidates___closed__5, &l_Lean_Elab_Structural_findRecArgCandidates___closed__5_once, _init_l_Lean_Elab_Structural_findRecArgCandidates___closed__5);
lean_inc(v___y_3678_);
v___x_3687_ = lean_array_to_list(v___y_3678_);
v___x_3688_ = lean_box(0);
v___x_3689_ = l_List_mapTR_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__6(v___x_3687_, v___x_3688_);
v___x_3690_ = l_Lean_MessageData_ofList(v___x_3689_);
v___x_3691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3686_);
lean_ctor_set(v___x_3691_, 1, v___x_3690_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(v___x_3671_, v___x_3691_, v___y_3675_, v___y_3676_, v___y_3674_, v___y_3673_);
v___y_3692_ = _res.v0;
v___y_3693_ = _res.v1;
}
if (v___y_3693_ == 0)
{
lean_dec(v___y_3692_);
v___y_3660_ = v___y_3678_;
v___y_3661_ = v___y_3675_;
v___y_3662_ = v___y_3676_;
v___y_3663_ = v___y_3674_;
v___y_3664_ = v___y_3673_;
goto v___jp_3659_;
}
else
{
uint8_t v_tag_3694_; 
lean_dec(v___y_3678_);
lean_dec_ref(v___x_3634_);
lean_del_object(v___x_3629_);
lean_del_object(v___x_3625_);
lean_dec(v_fst_3623_);
lean_dec_ref(v_values_3595_);
lean_dec_ref(v_xs_3594_);
v_tag_3694_ = 1;
struct lean_results_1 _res = {v___y_3692_, v_tag_3694_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3695_; 
lean_dec_ref(v___x_3634_);
lean_del_object(v___x_3629_);
lean_del_object(v___x_3625_);
lean_dec(v_fst_3623_);
lean_dec_ref(v_values_3595_);
lean_dec_ref(v_xs_3594_);
v_tag_3695_ = 1;
struct lean_results_1 _res = {v___y_3678_, v_tag_3695_};
return _res;
}
}
v___jp_3696_:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
v___x_3701_ = ((lean_object*)(l_Lean_Elab_Structural_findRecArgCandidates___closed__6));
v___x_3702_ = lean_array_get_size(v___x_3634_);
v___x_3703_ = lean_nat_dec_lt(v___x_3602_, v___x_3702_);
if (v___x_3703_ == 0)
{
v___y_3673_ = v___y_3700_;
v___y_3674_ = v___y_3699_;
v___y_3675_ = v___y_3697_;
v___y_3676_ = v___y_3698_;
v___y_3677_ = v___x_3701_;
goto v___jp_3672_;
}
else
{
size_t v___x_3704_; lean_object* v___x_3705_; 
v___x_3704_ = lean_usize_of_nat(v___x_3702_);
v___x_3705_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_findRecArgCandidates_spec__7(v___x_3634_, v___x_3617_, v___x_3704_, v___x_3701_);
v___y_3673_ = v___y_3700_;
v___y_3674_ = v___y_3699_;
v___y_3675_ = v___y_3697_;
v___y_3676_ = v___y_3698_;
v___y_3677_ = v___x_3705_;
goto v___jp_3672_;
}
}
}
}
}
else
{
uint8_t v_tag_3730_; 
lean_dec_ref(v_values_3595_);
lean_dec_ref(v_xs_3594_);
v_tag_3730_ = 1;
struct lean_results_1 _res = {v___y_3618_, v_tag_3730_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_findRecArgCandidates___boxed(lean_object* v_fnNames_3731_, lean_object* v_fixedParamPerms_3732_, lean_object* v_xs_3733_, lean_object* v_values_3734_, lean_object* v_termMeasure_x3fs_3735_, lean_object* v_a_3736_, lean_object* v_a_3737_, lean_object* v_a_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_){
_start:
{
lean_object* v_res_3741_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_findRecArgCandidates(v_fnNames_3731_, v_fixedParamPerms_3732_, v_xs_3733_, v_values_3734_, v_termMeasure_x3fs_3735_, v_a_3736_, v_a_3737_, v_a_3738_, v_a_3739_);
v_res_3741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3741_, 0, _res.v0);
}
lean_dec(v_a_3739_);
lean_dec_ref(v_a_3738_);
lean_dec(v_a_3737_);
lean_dec_ref(v_a_3736_);
lean_dec_ref(v_fnNames_3731_);
return v_res_3741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4(lean_object* v_a_3742_, lean_object* v_as_3743_, size_t v_sz_3744_, size_t v_i_3745_, lean_object* v_b_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___redArg(v_a_3742_, v_as_3743_, v_sz_3744_, v_i_3745_, v_b_3746_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4___boxed(lean_object* v_a_3754_, lean_object* v_as_3755_, lean_object* v_sz_3756_, lean_object* v_i_3757_, lean_object* v_b_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_){
_start:
{
size_t v_sz_boxed_3764_; size_t v_i_boxed_3765_; lean_object* v_res_3766_; 
v_sz_boxed_3764_ = lean_unbox_usize(v_sz_3756_);
lean_dec(v_sz_3756_);
v_i_boxed_3765_ = lean_unbox_usize(v_i_3757_);
lean_dec(v_i_3757_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_findRecArgCandidates_spec__4(v_a_3754_, v_as_3755_, v_sz_boxed_3764_, v_i_boxed_3765_, v_b_3758_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_);
v_res_3766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3766_, 0, _res.v0);
}
lean_dec(v___y_3762_);
lean_dec_ref(v___y_3761_);
lean_dec(v___y_3760_);
lean_dec_ref(v___y_3759_);
lean_dec_ref(v_as_3755_);
return v_res_3766_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg(lean_object* v_constName_3767_, uint8_t v_skipRealize_3768_, lean_object* v___y_3769_){
_start:
{
lean_object* v___x_3771_; lean_object* v_env_3772_; uint8_t v___x_3773_; uint8_t v_tag_3774_; lean_object* v___x_3775_; 
v___x_3771_ = lean_st_ref_get(v___y_3769_);
v_env_3772_ = lean_ctor_get(v___x_3771_, 0);
lean_inc_ref(v_env_3772_);
lean_dec(v___x_3771_);
v___x_3773_ = l_Lean_Environment_contains(v_env_3772_, v_constName_3767_, v_skipRealize_3768_);
lean_dec_ref(v_env_3772_);
v_tag_3774_ = 0;
v___x_3775_ = lean_box(v___x_3773_);
struct lean_results_1 _res = {v___x_3775_, v_tag_3774_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg___boxed(lean_object* v_constName_3776_, lean_object* v_skipRealize_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_){
_start:
{
uint8_t v_skipRealize_boxed_3780_; lean_object* v_res_3781_; 
v_skipRealize_boxed_3780_ = lean_unbox(v_skipRealize_3777_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg(v_constName_3776_, v_skipRealize_boxed_3780_, v___y_3778_);
v_res_3781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3781_, 0, _res.v0);
}
lean_dec(v___y_3778_);
lean_dec(v_constName_3776_);
return v_res_3781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0(lean_object* v_constName_3782_, uint8_t v_skipRealize_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_){
_start:
{
return l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg(v_constName_3782_, v_skipRealize_3783_, v___y_3787_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___boxed(lean_object* v_constName_3791_, lean_object* v_skipRealize_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_){
_start:
{
uint8_t v_skipRealize_boxed_3798_; lean_object* v_res_3799_; 
v_skipRealize_boxed_3798_ = lean_unbox(v_skipRealize_3792_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0(v_constName_3791_, v_skipRealize_boxed_3798_, v___y_3793_, v___y_3794_, v___y_3795_, v___y_3796_);
v_res_3799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3799_, 0, _res.v0);
}
lean_dec(v___y_3796_);
lean_dec_ref(v___y_3795_);
lean_dec(v___y_3794_);
lean_dec_ref(v___y_3793_);
lean_dec(v_constName_3791_);
return v_res_3799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg(lean_object* v_x_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_){
_start:
{
lean_object* v___y_3806_; uint8_t v___y_3807_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_3802_, v___y_3804_);
v___y_3806_ = _res.v0;
v___y_3807_ = _res.v1;
}
if (v___y_3807_ == 0)
{
lean_object* v___x_3808_; 
lean_inc(v___y_3804_);
lean_inc_ref(v___y_3803_);
lean_inc(v___y_3802_);
lean_inc_ref(v___y_3801_);
v___x_3808_ = lean_apply_5(v_x_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, lean_box(0));
if (lean_ptr_tag(v___x_3808_) == 0)
{
lean_dec(v___y_3806_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3808_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3808_);
lean_dec_ref(v___x_3808_);
return _res;
}
else
{
lean_object* v_a_3809_; uint8_t v___x_3810_; 
v_a_3809_ = lean_ctor_get(v___x_3808_, 0);
lean_inc(v_a_3809_);
v___x_3810_ = l_Lean_Exception_isInterrupt(v_a_3809_);
if (v___x_3810_ == 0)
{
uint8_t v___x_3811_; 
lean_inc(v_a_3809_);
v___x_3811_ = l_Lean_Exception_isRuntime(v_a_3809_);
if (v___x_3811_ == 0)
{
lean_object* v___y_3812_; uint8_t v___y_3813_; 
lean_dec_ref_known(v___x_3808_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_3806_, v___y_3802_, v___y_3804_);
v___y_3812_ = _res.v0;
v___y_3813_ = _res.v1;
}
if (v___y_3813_ == 0)
{
uint8_t v_tag_3814_; 
lean_dec(v___y_3812_);
v_tag_3814_ = 1;
struct lean_results_1 _res = {v_a_3809_, v_tag_3814_};
return _res;
}
else
{
uint8_t v_tag_3815_; 
lean_dec(v_a_3809_);
v_tag_3815_ = 1;
struct lean_results_1 _res = {v___y_3812_, v_tag_3815_};
return _res;
}
}
else
{
lean_dec(v_a_3809_);
lean_dec(v___y_3806_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3808_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3808_);
lean_dec_ref(v___x_3808_);
return _res;
}
}
else
{
lean_dec(v_a_3809_);
lean_dec(v___y_3806_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3808_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3808_);
lean_dec_ref(v___x_3808_);
return _res;
}
}
}
else
{
uint8_t v_tag_3816_; 
lean_dec_ref(v_x_3800_);
v_tag_3816_ = 1;
struct lean_results_1 _res = {v___y_3806_, v_tag_3816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg___boxed(lean_object* v_x_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_){
_start:
{
lean_object* v_res_3823_; 
{
struct lean_results_1 _res = l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg(v_x_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_);
v_res_3823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3823_, 0, _res.v0);
}
lean_dec(v___y_3821_);
lean_dec_ref(v___y_3820_);
lean_dec(v___y_3819_);
lean_dec_ref(v___y_3818_);
return v_res_3823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1(lean_object* v_00_u03b1_3824_, lean_object* v_x_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_){
_start:
{
return l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg(v_x_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_);
}
}
LEAN_EXPORT lean_object* l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___boxed(lean_object* v_00_u03b1_3833_, lean_object* v_x_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_){
_start:
{
lean_object* v_res_3840_; 
{
struct lean_results_1 _res = l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1(v_00_u03b1_3833_, v_x_3834_, v___y_3835_, v___y_3836_, v___y_3837_, v___y_3838_);
v_res_3840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3840_, 0, _res.v0);
}
lean_dec(v___y_3838_);
lean_dec_ref(v___y_3837_);
lean_dec(v___y_3836_);
lean_dec_ref(v___y_3835_);
return v_res_3840_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3842_; lean_object* v___x_3843_; 
v___x_3842_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__0));
v___x_3843_ = l_Lean_stringToMessageData(v___x_3842_);
return v___x_3843_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3845_; lean_object* v___x_3846_; 
v___x_3845_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__2));
v___x_3846_ = l_Lean_stringToMessageData(v___x_3845_);
return v___x_3846_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0(lean_object* v___x_3847_, uint8_t v___x_3848_, lean_object* v_group_3849_, lean_object* v_k_3850_, lean_object* v_comb_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_){
_start:
{
lean_object* v___y_3857_; uint8_t v___y_3858_; 
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Elab_Structural_tryCandidates_spec__0___redArg(v___x_3847_, v___x_3848_, v___y_3855_);
v___y_3857_ = _res.v0;
v___y_3858_ = _res.v1;
}
if (v___y_3858_ == 0)
{
uint8_t v___x_3859_; 
v___x_3859_ = lean_unbox(v___y_3857_);
lean_dec(v___y_3857_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___y_3865_; uint8_t v___y_3866_; 
v___x_3860_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__1);
v___x_3861_ = l_Lean_Elab_Structural_IndGroupInst_toMessageData(v_group_3849_);
v___x_3862_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3862_, 0, v___x_3860_);
lean_ctor_set(v___x_3862_, 1, v___x_3861_);
v___x_3863_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___closed__3);
v___x_3864_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3864_, 0, v___x_3862_);
lean_ctor_set(v___x_3864_, 1, v___x_3863_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_3864_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_);
v___y_3865_ = _res.v0;
v___y_3866_ = _res.v1;
}
if (v___y_3866_ == 0)
{
lean_object* v___x_3867_; 
lean_dec(v___y_3865_);
v___x_3867_ = lean_apply_6(v_k_3850_, v_comb_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3867_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3867_);
lean_dec_ref(v___x_3867_);
return _res;
}
else
{
uint8_t v_tag_3868_; 
lean_dec(v___y_3855_);
lean_dec_ref(v___y_3854_);
lean_dec(v___y_3853_);
lean_dec_ref(v___y_3852_);
lean_dec_ref(v_comb_3851_);
lean_dec_ref(v_k_3850_);
v_tag_3868_ = 1;
struct lean_results_1 _res = {v___y_3865_, v_tag_3868_};
return _res;
}
}
else
{
lean_object* v___x_3869_; 
lean_dec_ref(v_group_3849_);
v___x_3869_ = lean_apply_6(v_k_3850_, v_comb_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3869_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3869_);
lean_dec_ref(v___x_3869_);
return _res;
}
}
else
{
uint8_t v_tag_3870_; 
lean_dec(v___y_3855_);
lean_dec_ref(v___y_3854_);
lean_dec(v___y_3853_);
lean_dec_ref(v___y_3852_);
lean_dec_ref(v_comb_3851_);
lean_dec_ref(v_k_3850_);
lean_dec_ref(v_group_3849_);
v_tag_3870_ = 1;
struct lean_results_1 _res = {v___y_3857_, v_tag_3870_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___boxed(lean_object* v___x_3871_, lean_object* v___x_3872_, lean_object* v_group_3873_, lean_object* v_k_3874_, lean_object* v_comb_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_){
_start:
{
uint8_t v___x_3455__boxed_3881_; lean_object* v_res_3882_; 
v___x_3455__boxed_3881_ = lean_unbox(v___x_3872_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0(v___x_3871_, v___x_3455__boxed_3881_, v_group_3873_, v_k_3874_, v_comb_3875_, v___y_3876_, v___y_3877_, v___y_3878_, v___y_3879_);
v_res_3882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3882_, 0, _res.v0);
}
lean_dec(v___x_3871_);
return v_res_3882_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3884_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__0));
v___x_3885_ = l_Lean_stringToMessageData(v___x_3884_);
return v___x_3885_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3886_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__4));
v___x_3887_ = l_Lean_stringToMessageData(v___x_3886_);
return v___x_3887_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg(lean_object* v_k_3888_, lean_object* v_fnNames_3889_, lean_object* v_xs_3890_, lean_object* v_values_3891_, lean_object* v_as_3892_, size_t v_sz_3893_, size_t v_i_3894_, lean_object* v_b_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_){
_start:
{
uint8_t v___x_3901_; 
v___x_3901_ = lean_usize_dec_lt(v_i_3894_, v_sz_3893_);
if (v___x_3901_ == 0)
{
uint8_t v_tag_3902_; 
lean_dec_ref(v_values_3891_);
lean_dec_ref(v_xs_3890_);
lean_dec_ref(v_k_3888_);
v_tag_3902_ = 0;
struct lean_results_1 _res = {v_b_3895_, v_tag_3902_};
return _res;
}
else
{
lean_object* v_snd_3903_; lean_object* v___x_3905_; uint8_t v_isShared_3906_; uint8_t v_isSharedCheck_3953_; 
v_snd_3903_ = lean_ctor_get(v_b_3895_, 1);
v_isSharedCheck_3953_ = !lean_is_exclusive(v_b_3895_);
if (v_isSharedCheck_3953_ == 0)
{
lean_object* v_unused_3954_; 
v_unused_3954_ = lean_ctor_get(v_b_3895_, 0);
lean_dec(v_unused_3954_);
v___x_3905_ = v_b_3895_;
v_isShared_3906_ = v_isSharedCheck_3953_;
goto v_resetjp_3904_;
}
else
{
lean_inc(v_snd_3903_);
lean_dec(v_b_3895_);
v___x_3905_ = lean_box(0);
v_isShared_3906_ = v_isSharedCheck_3953_;
goto v_resetjp_3904_;
}
v_resetjp_3904_:
{
lean_object* v_a_3907_; lean_object* v_group_3908_; lean_object* v_comb_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3952_; 
v_a_3907_ = lean_array_uget(v_as_3892_, v_i_3894_);
v_group_3908_ = lean_ctor_get(v_a_3907_, 0);
v_comb_3909_ = lean_ctor_get(v_a_3907_, 1);
v_isSharedCheck_3952_ = !lean_is_exclusive(v_a_3907_);
if (v_isSharedCheck_3952_ == 0)
{
v___x_3911_ = v_a_3907_;
v_isShared_3912_ = v_isSharedCheck_3952_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_comb_3909_);
lean_inc(v_group_3908_);
lean_dec(v_a_3907_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3952_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v_toIndGroupInfo_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___f_3918_; lean_object* v___y_3919_; uint8_t v___y_3920_; 
v_toIndGroupInfo_3913_ = lean_ctor_get(v_group_3908_, 0);
v___x_3914_ = lean_box(0);
v___x_3915_ = lean_unsigned_to_nat(0u);
v___x_3916_ = l_Lean_Elab_Structural_IndGroupInfo_brecOnName(v_toIndGroupInfo_3913_, v___x_3915_);
v___x_3917_ = lean_box(v___x_3901_);
lean_inc_ref(v_comb_3909_);
lean_inc_ref(v_k_3888_);
v___f_3918_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_3918_, 0, v___x_3916_);
lean_closure_set(v___f_3918_, 1, v___x_3917_);
lean_closure_set(v___f_3918_, 2, v_group_3908_);
lean_closure_set(v___f_3918_, 3, v_k_3888_);
lean_closure_set(v___f_3918_, 4, v_comb_3909_);
{
struct lean_results_1 _res = l_Lean_commitIfNoEx___at___00Lean_Elab_Structural_tryCandidates_spec__1___redArg(v___f_3918_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
v___y_3919_ = _res.v0;
v___y_3920_ = _res.v1;
}
if (v___y_3920_ == 0)
{
lean_object* v___x_3921_; lean_object* v___x_3923_; 
lean_del_object(v___x_3911_);
lean_dec_ref(v_comb_3909_);
lean_dec_ref(v_values_3891_);
lean_dec_ref(v_xs_3890_);
lean_dec_ref(v_k_3888_);
v___x_3921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3921_, 0, v___y_3919_);
if (v_isShared_3906_ == 0)
{
lean_ctor_set(v___x_3905_, 0, v___x_3921_);
v___x_3923_ = v___x_3905_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v___x_3921_);
lean_ctor_set(v_reuseFailAlloc_3925_, 1, v_snd_3903_);
v___x_3923_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
uint8_t v_tag_3924_; 
v_tag_3924_ = 0;
struct lean_results_1 _res = {v___x_3923_, v_tag_3924_};
return _res;
}
}
else
{
uint8_t v___x_3926_; 
v___x_3926_ = l_Lean_Exception_isInterrupt(v___y_3919_);
if (v___x_3926_ == 0)
{
uint8_t v___x_3927_; 
lean_inc(v___y_3919_);
v___x_3927_ = l_Lean_Exception_isRuntime(v___y_3919_);
if (v___x_3927_ == 0)
{
lean_object* v___y_3928_; uint8_t v___y_3929_; 
lean_inc_ref(v_values_3891_);
lean_inc_ref(v_xs_3890_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_prettyParameterSet(v_fnNames_3889_, v_xs_3890_, v_values_3891_, v_comb_3909_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
v___y_3928_ = _res.v0;
v___y_3929_ = _res.v1;
}
if (v___y_3929_ == 0)
{
lean_object* v___x_3930_; lean_object* v___x_3932_; 
v___x_3930_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__1);
if (v_isShared_3912_ == 0)
{
lean_ctor_set_tag(v___x_3911_, 8);
lean_ctor_set(v___x_3911_, 1, v___y_3928_);
lean_ctor_set(v___x_3911_, 0, v___x_3930_);
v___x_3932_ = v___x_3911_;
goto v_reusejp_3931_;
}
else
{
lean_object* v_reuseFailAlloc_3948_; 
v_reuseFailAlloc_3948_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3948_, 0, v___x_3930_);
lean_ctor_set(v_reuseFailAlloc_3948_, 1, v___y_3928_);
v___x_3932_ = v_reuseFailAlloc_3948_;
goto v_reusejp_3931_;
}
v_reusejp_3931_:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3942_; 
v___x_3933_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Structural_getRecArgInfos_spec__1___redArg___closed__3);
v___x_3934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3934_, 0, v___x_3932_);
lean_ctor_set(v___x_3934_, 1, v___x_3933_);
v___x_3935_ = l_Lean_Exception_toMessageData(v___y_3919_);
lean_dec(v___y_3919_);
v___x_3936_ = l_Lean_indentD(v___x_3935_);
v___x_3937_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3937_, 0, v___x_3934_);
lean_ctor_set(v___x_3937_, 1, v___x_3936_);
v___x_3938_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___closed__2);
v___x_3939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3939_, 0, v___x_3937_);
lean_ctor_set(v___x_3939_, 1, v___x_3938_);
v___x_3940_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3940_, 0, v_snd_3903_);
lean_ctor_set(v___x_3940_, 1, v___x_3939_);
if (v_isShared_3906_ == 0)
{
lean_ctor_set(v___x_3905_, 1, v___x_3940_);
lean_ctor_set(v___x_3905_, 0, v___x_3914_);
v___x_3942_ = v___x_3905_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_3947_; 
v_reuseFailAlloc_3947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3947_, 0, v___x_3914_);
lean_ctor_set(v_reuseFailAlloc_3947_, 1, v___x_3940_);
v___x_3942_ = v_reuseFailAlloc_3947_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
size_t v___x_3943_; size_t v___x_3944_; 
v___x_3943_ = ((size_t)1ULL);
v___x_3944_ = lean_usize_add(v_i_3894_, v___x_3943_);
v_i_3894_ = v___x_3944_;
v_b_3895_ = v___x_3942_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3949_; 
lean_dec(v___y_3919_);
lean_del_object(v___x_3911_);
lean_del_object(v___x_3905_);
lean_dec(v_snd_3903_);
lean_dec_ref(v_values_3891_);
lean_dec_ref(v_xs_3890_);
lean_dec_ref(v_k_3888_);
v_tag_3949_ = 1;
struct lean_results_1 _res = {v___y_3928_, v_tag_3949_};
return _res;
}
}
else
{
uint8_t v_tag_3950_; 
lean_del_object(v___x_3911_);
lean_dec_ref(v_comb_3909_);
lean_del_object(v___x_3905_);
lean_dec(v_snd_3903_);
lean_dec_ref(v_values_3891_);
lean_dec_ref(v_xs_3890_);
lean_dec_ref(v_k_3888_);
v_tag_3950_ = 1;
struct lean_results_1 _res = {v___y_3919_, v_tag_3950_};
return _res;
}
}
else
{
uint8_t v_tag_3951_; 
lean_del_object(v___x_3911_);
lean_dec_ref(v_comb_3909_);
lean_del_object(v___x_3905_);
lean_dec(v_snd_3903_);
lean_dec_ref(v_values_3891_);
lean_dec_ref(v_xs_3890_);
lean_dec_ref(v_k_3888_);
v_tag_3951_ = 1;
struct lean_results_1 _res = {v___y_3919_, v_tag_3951_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg___boxed(lean_object* v_k_3955_, lean_object* v_fnNames_3956_, lean_object* v_xs_3957_, lean_object* v_values_3958_, lean_object* v_as_3959_, lean_object* v_sz_3960_, lean_object* v_i_3961_, lean_object* v_b_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_){
_start:
{
size_t v_sz_boxed_3968_; size_t v_i_boxed_3969_; lean_object* v_res_3970_; 
v_sz_boxed_3968_ = lean_unbox_usize(v_sz_3960_);
lean_dec(v_sz_3960_);
v_i_boxed_3969_ = lean_unbox_usize(v_i_3961_);
lean_dec(v_i_3961_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg(v_k_3955_, v_fnNames_3956_, v_xs_3957_, v_values_3958_, v_as_3959_, v_sz_boxed_3968_, v_i_boxed_3969_, v_b_3962_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_);
v_res_3970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3970_, 0, _res.v0);
}
lean_dec(v___y_3966_);
lean_dec_ref(v___y_3965_);
lean_dec(v___y_3964_);
lean_dec_ref(v___y_3963_);
lean_dec_ref(v_as_3959_);
lean_dec_ref(v_fnNames_3956_);
return v_res_3970_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_tryCandidates___redArg___closed__1(void){
_start:
{
lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3972_ = ((lean_object*)(l_Lean_Elab_Structural_tryCandidates___redArg___closed__0));
v___x_3973_ = l_Lean_stringToMessageData(v___x_3972_);
return v___x_3973_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_tryCandidates___redArg___closed__3(void){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3975_ = ((lean_object*)(l_Lean_Elab_Structural_tryCandidates___redArg___closed__2));
v___x_3976_ = l_Lean_stringToMessageData(v___x_3975_);
return v___x_3976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_tryCandidates___redArg(lean_object* v_fnNames_3977_, lean_object* v_xs_3978_, lean_object* v_values_3979_, lean_object* v_candidates_3980_, lean_object* v_k_3981_, lean_object* v_a_3982_, lean_object* v_a_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_){
_start:
{
lean_object* v_candidates_3987_; lean_object* v_report_3988_; lean_object* v___x_3990_; uint8_t v_isShared_3991_; uint8_t v_isSharedCheck_4032_; 
v_candidates_3987_ = lean_ctor_get(v_candidates_3980_, 0);
v_report_3988_ = lean_ctor_get(v_candidates_3980_, 1);
v_isSharedCheck_4032_ = !lean_is_exclusive(v_candidates_3980_);
if (v_isSharedCheck_4032_ == 0)
{
v___x_3990_ = v_candidates_3980_;
v_isShared_3991_ = v_isSharedCheck_4032_;
goto v_resetjp_3989_;
}
else
{
lean_inc(v_report_3988_);
lean_inc(v_candidates_3987_);
lean_dec(v_candidates_3980_);
v___x_3990_ = lean_box(0);
v_isShared_3991_ = v_isSharedCheck_4032_;
goto v_resetjp_3989_;
}
v_resetjp_3989_:
{
lean_object* v___x_3992_; lean_object* v___x_3994_; 
v___x_3992_ = lean_box(0);
if (v_isShared_3991_ == 0)
{
lean_ctor_set(v___x_3990_, 0, v___x_3992_);
v___x_3994_ = v___x_3990_;
goto v_reusejp_3993_;
}
else
{
lean_object* v_reuseFailAlloc_4031_; 
v_reuseFailAlloc_4031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4031_, 0, v___x_3992_);
lean_ctor_set(v_reuseFailAlloc_4031_, 1, v_report_3988_);
v___x_3994_ = v_reuseFailAlloc_4031_;
goto v_reusejp_3993_;
}
v_reusejp_3993_:
{
size_t v_sz_3995_; size_t v___x_3996_; lean_object* v___y_3997_; uint8_t v___y_3998_; 
v_sz_3995_ = lean_array_size(v_candidates_3987_);
v___x_3996_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg(v_k_3981_, v_fnNames_3977_, v_xs_3978_, v_values_3979_, v_candidates_3987_, v_sz_3995_, v___x_3996_, v___x_3994_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_);
v___y_3997_ = _res.v0;
v___y_3998_ = _res.v1;
}
lean_dec_ref(v_candidates_3987_);
if (v___y_3998_ == 0)
{
lean_object* v_fst_3999_; 
v_fst_3999_ = lean_ctor_get(v___y_3997_, 0);
if (!lean_is_scalar(v_fst_3999_))
{
lean_object* v_val_4028_; uint8_t v_tag_4029_; 
lean_inc_ref(v_fst_3999_);
lean_dec(v___y_3997_);
v_val_4028_ = lean_ctor_get(v_fst_3999_, 0);
lean_inc(v_val_4028_);
lean_dec_ref_known(v_fst_3999_, 1);
v_tag_4029_ = 0;
struct lean_results_1 _res = {v_val_4028_, v_tag_4029_};
return _res;
}
else
{
lean_object* v_toCold_4000_; lean_object* v_options_4001_; lean_object* v_snd_4002_; lean_object* v___x_4004_; uint8_t v_isShared_4005_; uint8_t v_isSharedCheck_4026_; 
v_toCold_4000_ = lean_ctor_get(v_a_3984_, 0);
v_options_4001_ = lean_ctor_get(v_toCold_4000_, 2);
v_snd_4002_ = lean_ctor_get(v___y_3997_, 1);
v_isSharedCheck_4026_ = !lean_is_exclusive(v___y_3997_);
if (v_isSharedCheck_4026_ == 0)
{
lean_object* v_unused_4027_; 
v_unused_4027_ = lean_ctor_get(v___y_3997_, 0);
lean_dec(v_unused_4027_);
v___x_4004_ = v___y_3997_;
v_isShared_4005_ = v_isSharedCheck_4026_;
goto v_resetjp_4003_;
}
else
{
lean_inc(v_snd_4002_);
lean_dec(v___y_3997_);
v___x_4004_ = lean_box(0);
v_isShared_4005_ = v_isSharedCheck_4026_;
goto v_resetjp_4003_;
}
v_resetjp_4003_:
{
lean_object* v_inheritedTraceOptions_4006_; uint8_t v_hasTrace_4007_; lean_object* v___x_4008_; lean_object* v___x_4010_; 
v_inheritedTraceOptions_4006_ = lean_ctor_get(v_toCold_4000_, 11);
v_hasTrace_4007_ = lean_ctor_get_uint8(v_options_4001_, sizeof(void*)*1);
v___x_4008_ = lean_obj_once(&l_Lean_Elab_Structural_tryCandidates___redArg___closed__1, &l_Lean_Elab_Structural_tryCandidates___redArg___closed__1_once, _init_l_Lean_Elab_Structural_tryCandidates___redArg___closed__1);
if (v_isShared_4005_ == 0)
{
lean_ctor_set_tag(v___x_4004_, 8);
lean_ctor_set(v___x_4004_, 0, v___x_4008_);
v___x_4010_ = v___x_4004_;
goto v_reusejp_4009_;
}
else
{
lean_object* v_reuseFailAlloc_4025_; 
v_reuseFailAlloc_4025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4025_, 0, v___x_4008_);
lean_ctor_set(v_reuseFailAlloc_4025_, 1, v_snd_4002_);
v___x_4010_ = v_reuseFailAlloc_4025_;
goto v_reusejp_4009_;
}
v_reusejp_4009_:
{
if (v_hasTrace_4007_ == 0)
{
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_4010_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_);
}
else
{
lean_object* v___x_4013_; lean_object* v___x_4014_; uint8_t v___x_4015_; 
v___x_4013_ = ((lean_object*)(l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__9));
v___x_4014_ = lean_obj_once(&l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12, &l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12_once, _init_l_Lean_Elab_Structural_getRecArgInfos___lam__2___closed__12);
v___x_4015_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4006_, v_options_4001_, v___x_4014_);
if (v___x_4015_ == 0)
{
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_4010_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_);
}
else
{
lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___y_4020_; uint8_t v___y_4021_; 
v___x_4018_ = lean_obj_once(&l_Lean_Elab_Structural_tryCandidates___redArg___closed__3, &l_Lean_Elab_Structural_tryCandidates___redArg___closed__3_once, _init_l_Lean_Elab_Structural_tryCandidates___redArg___closed__3);
lean_inc_ref(v___x_4010_);
v___x_4019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4018_);
lean_ctor_set(v___x_4019_, 1, v___x_4010_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Structural_getRecArgInfos_spec__0(v___x_4013_, v___x_4019_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_);
v___y_4020_ = _res.v0;
v___y_4021_ = _res.v1;
}
if (v___y_4021_ == 0)
{
lean_dec(v___y_4020_);
return l_Lean_throwError___at___00Lean_Elab_Structural_getRecArgInfo_spec__0___redArg(v___x_4010_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_);
}
else
{
uint8_t v_tag_4024_; 
lean_dec_ref(v___x_4010_);
v_tag_4024_ = 1;
struct lean_results_1 _res = {v___y_4020_, v_tag_4024_};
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
uint8_t v_tag_4030_; 
v_tag_4030_ = 1;
struct lean_results_1 _res = {v___y_3997_, v_tag_4030_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_tryCandidates___redArg___boxed(lean_object* v_fnNames_4033_, lean_object* v_xs_4034_, lean_object* v_values_4035_, lean_object* v_candidates_4036_, lean_object* v_k_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_){
_start:
{
lean_object* v_res_4043_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_tryCandidates___redArg(v_fnNames_4033_, v_xs_4034_, v_values_4035_, v_candidates_4036_, v_k_4037_, v_a_4038_, v_a_4039_, v_a_4040_, v_a_4041_);
v_res_4043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4043_, 0, _res.v0);
}
lean_dec(v_a_4041_);
lean_dec_ref(v_a_4040_);
lean_dec(v_a_4039_);
lean_dec_ref(v_a_4038_);
lean_dec_ref(v_fnNames_4033_);
return v_res_4043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_tryCandidates(lean_object* v_00_u03b1_4044_, lean_object* v_fnNames_4045_, lean_object* v_xs_4046_, lean_object* v_values_4047_, lean_object* v_candidates_4048_, lean_object* v_k_4049_, lean_object* v_a_4050_, lean_object* v_a_4051_, lean_object* v_a_4052_, lean_object* v_a_4053_){
_start:
{
return l_Lean_Elab_Structural_tryCandidates___redArg(v_fnNames_4045_, v_xs_4046_, v_values_4047_, v_candidates_4048_, v_k_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_tryCandidates___boxed(lean_object* v_00_u03b1_4057_, lean_object* v_fnNames_4058_, lean_object* v_xs_4059_, lean_object* v_values_4060_, lean_object* v_candidates_4061_, lean_object* v_k_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_){
_start:
{
lean_object* v_res_4068_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_tryCandidates(v_00_u03b1_4057_, v_fnNames_4058_, v_xs_4059_, v_values_4060_, v_candidates_4061_, v_k_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
v_res_4068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4068_, 0, _res.v0);
}
lean_dec(v_a_4066_);
lean_dec_ref(v_a_4065_);
lean_dec(v_a_4064_);
lean_dec_ref(v_a_4063_);
lean_dec_ref(v_fnNames_4058_);
return v_res_4068_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2(lean_object* v_00_u03b1_4069_, lean_object* v_k_4070_, lean_object* v_fnNames_4071_, lean_object* v_xs_4072_, lean_object* v_values_4073_, lean_object* v_as_4074_, size_t v_sz_4075_, size_t v_i_4076_, lean_object* v_b_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___redArg(v_k_4070_, v_fnNames_4071_, v_xs_4072_, v_values_4073_, v_as_4074_, v_sz_4075_, v_i_4076_, v_b_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2___boxed(lean_object* v_00_u03b1_4085_, lean_object* v_k_4086_, lean_object* v_fnNames_4087_, lean_object* v_xs_4088_, lean_object* v_values_4089_, lean_object* v_as_4090_, lean_object* v_sz_4091_, lean_object* v_i_4092_, lean_object* v_b_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_){
_start:
{
size_t v_sz_boxed_4099_; size_t v_i_boxed_4100_; lean_object* v_res_4101_; 
v_sz_boxed_4099_ = lean_unbox_usize(v_sz_4091_);
lean_dec(v_sz_4091_);
v_i_boxed_4100_ = lean_unbox_usize(v_i_4092_);
lean_dec(v_i_4092_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_tryCandidates_spec__2(v_00_u03b1_4085_, v_k_4086_, v_fnNames_4087_, v_xs_4088_, v_values_4089_, v_as_4090_, v_sz_boxed_4099_, v_i_boxed_4100_, v_b_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_);
v_res_4101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4101_, 0, _res.v0);
}
lean_dec(v___y_4097_);
lean_dec_ref(v___y_4096_);
lean_dec(v___y_4095_);
lean_dec_ref(v___y_4094_);
lean_dec_ref(v_as_4090_);
lean_dec_ref(v_fnNames_4087_);
return v_res_4101_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_TerminationMeasure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_TerminationMeasure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Structural_maxCombinationSize = _init_l_Lean_Elab_Structural_maxCombinationSize();
lean_mark_persistent(l_Lean_Elab_Structural_maxCombinationSize);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_TerminationMeasure(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_TerminationMeasure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(builtin);
}
#ifdef __cplusplus
}
#endif
