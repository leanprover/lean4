// Lean compiler output
// Module: Lean.Meta.Tactic.Rewrite
// Imports: public import Lean.Meta.AppBuilder public import Lean.Meta.MatchUtil public import Lean.Meta.KAbstract public import Lean.Meta.Tactic.Apply public import Lean.Meta.BinderNameHint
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_checkProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_appendParentTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getMVarsNoDelayed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_postprocessAppMVars(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_tactic_skipAssignedInstances;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasBinderNameHint(lean_object*);
struct lean_results_1 l_Lean_Expr_resolveBinderNameHint(lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unsupported binder"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "application type mismatch"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "function expected"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "unexpected loose bound variable"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "type expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_a"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 106, 112, 29, 6, 211, 214, 169)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rewrite___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_MVarId_rewrite_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "Invalid rewrite argument: Expected an equality or iff proof or definition name, but"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__0 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__1;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "is "};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__2 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__3;
static const lean_array_object l_Lean_MVarId_rewrite___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__4 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__4_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__5 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__5_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__6 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__6_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Motive is dependent:"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__7 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__7_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__8;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 124, .m_capacity = 124, .m_length = 123, .m_data = "The `rewrite` tactic cannot substitute terms on which the type of the target expression depends. The type of the expression"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__9 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__9_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__10;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "\ndepends on the value"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__11 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__11_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__12;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "motive is not type correct:"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__13 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__13_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__14;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nError: "};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__15 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__15_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__16;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 355, .m_capacity = 355, .m_length = 354, .m_data = "\n\nExplanation: The `rewrite` tactic rewrites an expression `e` using an equality `a = b` by the following process. First, it looks for all `a` in `e`. Second, it tries to abstract these occurrences of `a` to create a function `m := fun _a => ...`, called the *motive*, with the property that `m a` is definitionally equal to `e`. Third, we observe that `"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__17 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__17_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__18;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` implies that `m a = m b`, which can be used with lemmas such as `"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__19 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__19_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__20;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__21 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__21_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mpr"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__22 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__22_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___lam__1___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__21_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_MVarId_rewrite___lam__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__23_value_aux_0),((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__22_value),LEAN_SCALAR_PTR_LITERAL(146, 109, 21, 40, 70, 113, 251, 6)}};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__23 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__23_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 355, .m_capacity = 355, .m_length = 354, .m_data = "` to change the goal. However, if `e` depends on specific properties of `a`, then the motive `m` might not typecheck.\n\nPossible solutions: use the `occs` configuration option of `rewrite` to limit which occurrences are rewritten, or use `simp` or `conv` mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and `"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__24 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__24_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__25;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__26 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__26_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___lam__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__26_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__27 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__27_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 118, .m_capacity = 118, .m_length = 117, .m_data = "` instances whose types depend on the rewritten term, and `simp` can apply user-defined `@[congr]` theorems as well)."};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__28 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__28_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__29;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Did not find an occurrence of the pattern"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__30 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__30_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__31;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "\nin the target expression"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__32 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__32_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__33;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 77, .m_capacity = 77, .m_length = 76, .m_data = "Invalid rewrite argument: The pattern to be substituted is a metavariable (`"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__34 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__34_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__35;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "`) in this equality"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__36 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__36_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__37;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "a value of type"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__38 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__38_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "a proof of"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__39 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__39_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__40 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__40_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___lam__1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__40_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__41 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__41_value;
static const lean_string_object l_Lean_MVarId_rewrite___lam__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__42 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__42_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___lam__1___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__42_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* l_Lean_MVarId_rewrite___lam__1___closed__43 = (const lean_object*)&l_Lean_MVarId_rewrite___lam__1___closed__43_value;
static lean_once_cell_t l_Lean_MVarId_rewrite___lam__1___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_rewrite___lam__1___closed__44;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rewrite___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_rewrite___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rewrite"};
static const lean_object* l_Lean_MVarId_rewrite___closed__0 = (const lean_object*)&l_Lean_MVarId_rewrite___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 67, 55, 19, 78, 216, 184, 166)}};
static const lean_object* l_Lean_MVarId_rewrite___closed__1 = (const lean_object*)&l_Lean_MVarId_rewrite___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_value_5_; lean_object* v_tail_6_; uint8_t v___x_7_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_value_5_ = lean_ctor_get(v_x_2_, 1);
v_tail_6_ = lean_ctor_get(v_x_2_, 2);
v___x_7_ = l_Lean_ExprStructEq_beq(v_key_4_, v_a_1_);
if (v___x_7_ == 0)
{
v_x_2_ = v_tail_6_;
goto _start;
}
else
{
lean_object* v___x_9_; 
lean_inc(v_value_5_);
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_value_5_);
return v___x_9_;
}
}
else
{
lean_object* v___x_3_; 
v___x_3_ = lean_box(0);
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg___boxed(lean_object* v_a_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(v_a_10_, v_x_11_);
lean_dec(v_x_11_);
lean_dec_ref(v_a_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(lean_object* v_m_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_buckets_15_; lean_object* v___x_16_; uint64_t v___x_17_; uint64_t v___x_18_; uint64_t v___x_19_; uint64_t v_fold_20_; uint64_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; size_t v___x_24_; size_t v___x_25_; size_t v___x_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v_buckets_15_ = lean_ctor_get(v_m_13_, 1);
v___x_16_ = lean_array_get_size(v_buckets_15_);
v___x_17_ = l_Lean_ExprStructEq_hash(v_a_14_);
v___x_18_ = 32ULL;
v___x_19_ = lean_uint64_shift_right(v___x_17_, v___x_18_);
v_fold_20_ = lean_uint64_xor(v___x_17_, v___x_19_);
v___x_21_ = 16ULL;
v___x_22_ = lean_uint64_shift_right(v_fold_20_, v___x_21_);
v___x_23_ = lean_uint64_xor(v_fold_20_, v___x_22_);
v___x_24_ = lean_uint64_to_usize(v___x_23_);
v___x_25_ = lean_usize_of_nat(v___x_16_);
v___x_26_ = ((size_t)1ULL);
v___x_27_ = lean_usize_sub(v___x_25_, v___x_26_);
v___x_28_ = lean_usize_land(v___x_24_, v___x_27_);
v___x_29_ = lean_array_uget_borrowed(v_buckets_15_, v___x_28_);
v___x_30_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(v_a_14_, v___x_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg___boxed(lean_object* v_m_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(v_m_31_, v_a_32_);
lean_dec_ref(v_a_32_);
lean_dec_ref(v_m_31_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0(lean_object* v_k_34_, lean_object* v___y_35_, lean_object* v_b_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v___x_42_; 
lean_inc(v___y_40_);
lean_inc_ref(v___y_39_);
lean_inc(v___y_38_);
lean_inc_ref(v___y_37_);
lean_inc(v___y_35_);
v___x_42_ = lean_apply_7(v_k_34_, v_b_36_, v___y_35_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_42_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_42_);
lean_dec_ref(v___x_42_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed(lean_object* v_k_43_, lean_object* v___y_44_, lean_object* v_b_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0(v_k_43_, v___y_44_, v_b_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_44_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(lean_object* v_name_52_, uint8_t v_bi_53_, lean_object* v_type_54_, lean_object* v_k_55_, uint8_t v_kind_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v___f_63_; lean_object* v___y_64_; uint8_t v___y_65_; 
lean_inc(v___y_57_);
v___f_63_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_63_, 0, v_k_55_);
lean_closure_set(v___f_63_, 1, v___y_57_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_52_, v_bi_53_, v_type_54_, v___f_63_, v_kind_56_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v___y_64_ = _res.v0;
v___y_65_ = _res.v1;
}
if (v___y_65_ == 0)
{
struct lean_results_1 _res = {v___y_64_, v___y_65_};
return _res;
}
else
{
uint8_t v_tag_66_; 
v_tag_66_ = 1;
struct lean_results_1 _res = {v___y_64_, v_tag_66_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___boxed(lean_object* v_name_67_, lean_object* v_bi_68_, lean_object* v_type_69_, lean_object* v_k_70_, lean_object* v_kind_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_){
_start:
{
uint8_t v_bi_boxed_78_; uint8_t v_kind_boxed_79_; lean_object* v_res_80_; 
v_bi_boxed_78_ = lean_unbox(v_bi_68_);
v_kind_boxed_79_ = lean_unbox(v_kind_71_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(v_name_67_, v_bi_boxed_78_, v_type_69_, v_k_70_, v_kind_boxed_79_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(lean_object* v_name_81_, lean_object* v_type_82_, lean_object* v_val_83_, lean_object* v_k_84_, uint8_t v_nondep_85_, uint8_t v_kind_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
lean_object* v___f_93_; lean_object* v___y_94_; uint8_t v___y_95_; 
lean_inc(v___y_87_);
v___f_93_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_93_, 0, v_k_84_);
lean_closure_set(v___f_93_, 1, v___y_87_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_81_, v_type_82_, v_val_83_, v___f_93_, v_nondep_85_, v_kind_86_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
v___y_94_ = _res.v0;
v___y_95_ = _res.v1;
}
if (v___y_95_ == 0)
{
struct lean_results_1 _res = {v___y_94_, v___y_95_};
return _res;
}
else
{
uint8_t v_tag_96_; 
v_tag_96_ = 1;
struct lean_results_1 _res = {v___y_94_, v_tag_96_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg___boxed(lean_object* v_name_97_, lean_object* v_type_98_, lean_object* v_val_99_, lean_object* v_k_100_, lean_object* v_nondep_101_, lean_object* v_kind_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
uint8_t v_nondep_boxed_109_; uint8_t v_kind_boxed_110_; lean_object* v_res_111_; 
v_nondep_boxed_109_ = lean_unbox(v_nondep_101_);
v_kind_boxed_110_ = lean_unbox(v_kind_102_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(v_name_97_, v_type_98_, v_val_99_, v_k_100_, v_nondep_boxed_109_, v_kind_boxed_110_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec(v___y_103_);
return v_res_111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(lean_object* v_msgData_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v___x_118_; lean_object* v_env_119_; uint8_t v___x_120_; lean_object* v_env_121_; lean_object* v___x_122_; lean_object* v_toCold_123_; lean_object* v_mctx_124_; lean_object* v_lctx_125_; lean_object* v_options_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v_tag_129_; 
v___x_118_ = lean_st_ref_get(v___y_116_);
v_env_119_ = lean_ctor_get(v___x_118_, 0);
lean_inc_ref(v_env_119_);
lean_dec(v___x_118_);
v___x_120_ = 0;
v_env_121_ = l_Lean_Environment_setRecordingDeps(v_env_119_, v___x_120_);
v___x_122_ = lean_st_ref_get(v___y_114_);
v_toCold_123_ = lean_ctor_get(v___y_115_, 0);
v_mctx_124_ = lean_ctor_get(v___x_122_, 0);
lean_inc_ref(v_mctx_124_);
lean_dec(v___x_122_);
v_lctx_125_ = lean_ctor_get(v___y_113_, 2);
v_options_126_ = lean_ctor_get(v_toCold_123_, 2);
lean_inc_ref(v_options_126_);
lean_inc_ref(v_lctx_125_);
v___x_127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_127_, 0, v_env_121_);
lean_ctor_set(v___x_127_, 1, v_mctx_124_);
lean_ctor_set(v___x_127_, 2, v_lctx_125_);
lean_ctor_set(v___x_127_, 3, v_options_126_);
v___x_128_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
lean_ctor_set(v___x_128_, 1, v_msgData_112_);
v_tag_129_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_129_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4___boxed(lean_object* v_msgData_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(v_msgData_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(lean_object* v_msg_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v_ref_143_; lean_object* v___y_144_; uint8_t v___y_145_; lean_object* v___x_146_; uint8_t v_tag_147_; 
v_ref_143_ = lean_ctor_get(v___y_140_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(v_msg_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
v___y_144_ = _res.v0;
v___y_145_ = _res.v1;
}
lean_inc(v_ref_143_);
v___x_146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_146_, 0, v_ref_143_);
lean_ctor_set(v___x_146_, 1, v___y_144_);
v_tag_147_ = 1;
struct lean_results_1 _res = {v___x_146_, v_tag_147_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg___boxed(lean_object* v_msg_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_){
_start:
{
lean_object* v_res_154_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v_msg_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec_ref(v___y_149_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(lean_object* v_a_155_, lean_object* v_b_156_, lean_object* v_x_157_){
_start:
{
if (!lean_is_scalar(v_x_157_))
{
lean_object* v_key_158_; lean_object* v_value_159_; lean_object* v_tail_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_172_; 
v_key_158_ = lean_ctor_get(v_x_157_, 0);
v_value_159_ = lean_ctor_get(v_x_157_, 1);
v_tail_160_ = lean_ctor_get(v_x_157_, 2);
v_isSharedCheck_172_ = !lean_is_exclusive(v_x_157_);
if (v_isSharedCheck_172_ == 0)
{
v___x_162_ = v_x_157_;
v_isShared_163_ = v_isSharedCheck_172_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_tail_160_);
lean_inc(v_value_159_);
lean_inc(v_key_158_);
lean_dec(v_x_157_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_172_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
uint8_t v___x_164_; 
v___x_164_ = l_Lean_ExprStructEq_beq(v_key_158_, v_a_155_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_165_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(v_a_155_, v_b_156_, v_tail_160_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 2, v___x_165_);
v___x_167_ = v___x_162_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_key_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_value_159_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v___x_165_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
return v___x_167_;
}
}
else
{
lean_object* v___x_170_; 
lean_dec(v_value_159_);
lean_dec(v_key_158_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v_b_156_);
lean_ctor_set(v___x_162_, 0, v_a_155_);
v___x_170_ = v___x_162_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v_a_155_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_b_156_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v_tail_160_);
v___x_170_ = v_reuseFailAlloc_171_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
return v___x_170_;
}
}
}
}
else
{
lean_dec(v_b_156_);
lean_dec_ref(v_a_155_);
return v_x_157_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(lean_object* v_x_173_, lean_object* v_x_174_){
_start:
{
if (!lean_is_scalar(v_x_174_))
{
lean_object* v_key_175_; lean_object* v_value_176_; lean_object* v_tail_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_200_; 
v_key_175_ = lean_ctor_get(v_x_174_, 0);
v_value_176_ = lean_ctor_get(v_x_174_, 1);
v_tail_177_ = lean_ctor_get(v_x_174_, 2);
v_isSharedCheck_200_ = !lean_is_exclusive(v_x_174_);
if (v_isSharedCheck_200_ == 0)
{
v___x_179_ = v_x_174_;
v_isShared_180_ = v_isSharedCheck_200_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_tail_177_);
lean_inc(v_value_176_);
lean_inc(v_key_175_);
lean_dec(v_x_174_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_200_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; uint64_t v___x_184_; uint64_t v_fold_185_; uint64_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; size_t v___x_189_; size_t v___x_190_; size_t v___x_191_; size_t v___x_192_; size_t v___x_193_; lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_181_ = lean_array_get_size(v_x_173_);
v___x_182_ = l_Lean_ExprStructEq_hash(v_key_175_);
v___x_183_ = 32ULL;
v___x_184_ = lean_uint64_shift_right(v___x_182_, v___x_183_);
v_fold_185_ = lean_uint64_xor(v___x_182_, v___x_184_);
v___x_186_ = 16ULL;
v___x_187_ = lean_uint64_shift_right(v_fold_185_, v___x_186_);
v___x_188_ = lean_uint64_xor(v_fold_185_, v___x_187_);
v___x_189_ = lean_uint64_to_usize(v___x_188_);
v___x_190_ = lean_usize_of_nat(v___x_181_);
v___x_191_ = ((size_t)1ULL);
v___x_192_ = lean_usize_sub(v___x_190_, v___x_191_);
v___x_193_ = lean_usize_land(v___x_189_, v___x_192_);
v___x_194_ = lean_array_uget_borrowed(v_x_173_, v___x_193_);
lean_inc(v___x_194_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 2, v___x_194_);
v___x_196_ = v___x_179_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v_key_175_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_value_176_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v___x_194_);
v___x_196_ = v_reuseFailAlloc_199_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_197_; 
v___x_197_ = lean_array_uset(v_x_173_, v___x_193_, v___x_196_);
v_x_173_ = v___x_197_;
v_x_174_ = v_tail_177_;
goto _start;
}
}
}
else
{
return v_x_173_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(lean_object* v_i_201_, lean_object* v_source_202_, lean_object* v_target_203_){
_start:
{
lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = lean_array_get_size(v_source_202_);
v___x_205_ = lean_nat_dec_lt(v_i_201_, v___x_204_);
if (v___x_205_ == 0)
{
lean_dec_ref(v_source_202_);
lean_dec(v_i_201_);
return v_target_203_;
}
else
{
lean_object* v_xs_206_; lean_object* v_es_207_; lean_object* v___x_208_; lean_object* v_source_209_; lean_object* v_target_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v_xs_206_ = lean_ensure_exclusive_array(v_source_202_);
v_es_207_ = lean_array_fget_borrowed(v_xs_206_, v_i_201_);
v___x_208_ = lean_box(0);
v_source_209_ = lean_array_fset_exclusive_no_dec(v_xs_206_, v_i_201_, v___x_208_);
v_target_210_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(v_target_203_, v_es_207_);
v___x_211_ = lean_unsigned_to_nat(1u);
v___x_212_ = lean_nat_add(v_i_201_, v___x_211_);
lean_dec(v_i_201_);
v_i_201_ = v___x_212_;
v_source_202_ = v_source_209_;
v_target_203_ = v_target_210_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(lean_object* v_data_214_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v_nbuckets_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_215_ = lean_array_get_size(v_data_214_);
v___x_216_ = lean_unsigned_to_nat(2u);
v_nbuckets_217_ = lean_nat_mul(v___x_215_, v___x_216_);
v___x_218_ = lean_unsigned_to_nat(0u);
v___x_219_ = lean_box(0);
v___x_220_ = lean_mk_array(v_nbuckets_217_, v___x_219_);
v___x_221_ = lean_array_propagate_mark(v_data_214_, v___x_220_);
v___x_222_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(v___x_218_, v_data_214_, v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(lean_object* v_a_223_, lean_object* v_x_224_){
_start:
{
if (!lean_is_scalar(v_x_224_))
{
lean_object* v_key_226_; lean_object* v_tail_227_; uint8_t v___x_228_; 
v_key_226_ = lean_ctor_get(v_x_224_, 0);
v_tail_227_ = lean_ctor_get(v_x_224_, 2);
v___x_228_ = l_Lean_ExprStructEq_beq(v_key_226_, v_a_223_);
if (v___x_228_ == 0)
{
v_x_224_ = v_tail_227_;
goto _start;
}
else
{
return v___x_228_;
}
}
else
{
uint8_t v___x_225_; 
v___x_225_ = 0;
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_230_, lean_object* v_x_231_){
_start:
{
uint8_t v_res_232_; lean_object* v_r_233_; 
v_res_232_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(v_a_230_, v_x_231_);
lean_dec(v_x_231_);
lean_dec_ref(v_a_230_);
v_r_233_ = lean_box(v_res_232_);
return v_r_233_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(lean_object* v_m_234_, lean_object* v_a_235_, lean_object* v_b_236_){
_start:
{
lean_object* v_size_237_; lean_object* v_buckets_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_281_; 
v_size_237_ = lean_ctor_get(v_m_234_, 0);
v_buckets_238_ = lean_ctor_get(v_m_234_, 1);
v_isSharedCheck_281_ = !lean_is_exclusive(v_m_234_);
if (v_isSharedCheck_281_ == 0)
{
v___x_240_ = v_m_234_;
v_isShared_241_ = v_isSharedCheck_281_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_buckets_238_);
lean_inc(v_size_237_);
lean_dec(v_m_234_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_281_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; uint64_t v___x_243_; uint64_t v___x_244_; uint64_t v___x_245_; uint64_t v_fold_246_; uint64_t v___x_247_; uint64_t v___x_248_; uint64_t v___x_249_; size_t v___x_250_; size_t v___x_251_; size_t v___x_252_; size_t v___x_253_; size_t v___x_254_; lean_object* v_bkt_255_; uint8_t v___x_256_; 
v___x_242_ = lean_array_get_size(v_buckets_238_);
v___x_243_ = l_Lean_ExprStructEq_hash(v_a_235_);
v___x_244_ = 32ULL;
v___x_245_ = lean_uint64_shift_right(v___x_243_, v___x_244_);
v_fold_246_ = lean_uint64_xor(v___x_243_, v___x_245_);
v___x_247_ = 16ULL;
v___x_248_ = lean_uint64_shift_right(v_fold_246_, v___x_247_);
v___x_249_ = lean_uint64_xor(v_fold_246_, v___x_248_);
v___x_250_ = lean_uint64_to_usize(v___x_249_);
v___x_251_ = lean_usize_of_nat(v___x_242_);
v___x_252_ = ((size_t)1ULL);
v___x_253_ = lean_usize_sub(v___x_251_, v___x_252_);
v___x_254_ = lean_usize_land(v___x_250_, v___x_253_);
v_bkt_255_ = lean_array_uget_borrowed(v_buckets_238_, v___x_254_);
v___x_256_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(v_a_235_, v_bkt_255_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; lean_object* v_size_x27_258_; lean_object* v___x_259_; lean_object* v_buckets_x27_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_257_ = lean_unsigned_to_nat(1u);
v_size_x27_258_ = lean_nat_add(v_size_237_, v___x_257_);
lean_dec(v_size_237_);
lean_inc(v_bkt_255_);
v___x_259_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_259_, 0, v_a_235_);
lean_ctor_set(v___x_259_, 1, v_b_236_);
lean_ctor_set(v___x_259_, 2, v_bkt_255_);
v_buckets_x27_260_ = lean_array_uset(v_buckets_238_, v___x_254_, v___x_259_);
v___x_261_ = lean_unsigned_to_nat(4u);
v___x_262_ = lean_nat_mul(v_size_x27_258_, v___x_261_);
v___x_263_ = lean_unsigned_to_nat(3u);
v___x_264_ = lean_nat_div(v___x_262_, v___x_263_);
lean_dec(v___x_262_);
v___x_265_ = lean_array_get_size(v_buckets_x27_260_);
v___x_266_ = lean_nat_dec_le(v___x_264_, v___x_265_);
lean_dec(v___x_264_);
if (v___x_266_ == 0)
{
lean_object* v_val_267_; lean_object* v___x_269_; 
v_val_267_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(v_buckets_x27_260_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 1, v_val_267_);
lean_ctor_set(v___x_240_, 0, v_size_x27_258_);
v___x_269_ = v___x_240_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_size_x27_258_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v_val_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
else
{
lean_object* v___x_272_; 
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 1, v_buckets_x27_260_);
lean_ctor_set(v___x_240_, 0, v_size_x27_258_);
v___x_272_ = v___x_240_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_size_x27_258_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_buckets_x27_260_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
}
else
{
lean_object* v___x_274_; lean_object* v_buckets_x27_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
lean_inc(v_bkt_255_);
v___x_274_ = lean_box(0);
v_buckets_x27_275_ = lean_array_uset(v_buckets_238_, v___x_254_, v___x_274_);
v___x_276_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(v_a_235_, v_b_236_, v_bkt_255_);
v___x_277_ = lean_array_uset(v_buckets_x27_275_, v___x_254_, v___x_276_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 1, v___x_277_);
v___x_279_ = v___x_240_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_size_237_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v___x_277_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(lean_object* v_fst_282_, lean_object* v_a_283_, lean_object* v_____r_284_, lean_object* v_fType_x3f_285_, lean_object* v_j_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v_tag_297_; 
v___x_293_ = lean_array_push(v_fst_282_, v_a_283_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v_fType_x3f_285_);
lean_ctor_set(v___x_294_, 1, v_j_286_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v___x_296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
v_tag_297_ = 0;
struct lean_results_1 _res = {v___x_296_, v_tag_297_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0___boxed(lean_object* v_fst_298_, lean_object* v_a_299_, lean_object* v_____r_300_, lean_object* v_fType_x3f_301_, lean_object* v_j_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_298_, v_a_299_, v_____r_300_, v_fType_x3f_301_, v_j_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0(lean_object* v_xs_310_, uint8_t v_isType_311_, lean_object* v_e_312_, lean_object* v_a_313_, lean_object* v_b_314_, lean_object* v_x_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = lean_array_push(v_xs_310_, v_x_315_);
if (v_isType_311_ == 0)
{
uint8_t v___x_323_; 
v___x_323_ = l_Lean_Expr_isForall(v_e_312_);
return l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_313_, v___x_322_, v___x_323_, v_b_314_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
}
else
{
return l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_313_, v___x_322_, v_isType_311_, v_b_314_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0___boxed(lean_object* v_xs_328_, lean_object* v_isType_329_, lean_object* v_e_330_, lean_object* v_a_331_, lean_object* v_b_332_, lean_object* v_x_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
uint8_t v_isType_boxed_340_; lean_object* v_res_341_; 
v_isType_boxed_340_ = lean_unbox(v_isType_329_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0(v_xs_328_, v_isType_boxed_340_, v_e_330_, v_a_331_, v_b_332_, v_x_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v_e_330_);
return v_res_341_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1(void){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__0));
v___x_344_ = l_Lean_stringToMessageData(v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1___boxed(lean_object* v_xs_345_, lean_object* v_a_346_, lean_object* v_isType_347_, lean_object* v_body_348_, lean_object* v_x_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
uint8_t v_isType_boxed_356_; lean_object* v_res_357_; 
v_isType_boxed_356_ = lean_unbox(v_isType_347_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1(v_xs_345_, v_a_346_, v_isType_boxed_356_, v_body_348_, v_x_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v_res_357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_357_, 0, _res.v0);
}
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
lean_dec(v___y_350_);
return v_res_357_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__0));
v___x_362_ = l_Lean_stringToMessageData(v___x_361_);
return v___x_362_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3(void){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__2));
v___x_365_ = l_Lean_stringToMessageData(v___x_364_);
return v___x_365_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(lean_object* v_a_366_, uint8_t v___x_367_, lean_object* v_a_368_, lean_object* v_as_369_, size_t v_sz_370_, size_t v_i_371_, lean_object* v_b_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v___y_380_; uint8_t v___x_391_; 
v___x_391_ = lean_usize_dec_lt(v_i_371_, v_sz_370_);
if (v___x_391_ == 0)
{
uint8_t v_tag_392_; 
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_tag_392_ = 0;
struct lean_results_1 _res = {v_b_372_, v_tag_392_};
return _res;
}
else
{
lean_object* v_snd_393_; lean_object* v_fst_394_; lean_object* v_fst_395_; lean_object* v_snd_396_; lean_object* v_a_397_; lean_object* v___y_398_; uint8_t v___y_399_; 
v_snd_393_ = lean_ctor_get(v_b_372_, 1);
lean_inc(v_snd_393_);
v_fst_394_ = lean_ctor_get(v_b_372_, 0);
lean_inc(v_fst_394_);
lean_dec_ref(v_b_372_);
v_fst_395_ = lean_ctor_get(v_snd_393_, 0);
lean_inc(v_fst_395_);
v_snd_396_ = lean_ctor_get(v_snd_393_, 1);
lean_inc(v_snd_396_);
lean_dec(v_snd_393_);
v_a_397_ = lean_array_uget_borrowed(v_as_369_, v_i_371_);
lean_inc(v_a_397_);
lean_inc_ref(v_a_366_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_366_, v_a_397_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_);
v___y_398_ = _res.v0;
v___y_399_ = _res.v1;
}
if (v___y_399_ == 0)
{
lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v_fType_x3f_412_; lean_object* v_j_413_; lean_object* v___y_414_; lean_object* v___y_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___x_421_; lean_object* v___y_423_; lean_object* v_j_424_; lean_object* v_fType_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v_fType_x3f_452_; lean_object* v_val_453_; lean_object* v_j_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_457_; lean_object* v___y_458_; lean_object* v___y_459_; 
v___x_421_ = lean_array_get_size(v_fst_394_);
if (!lean_is_scalar(v_fst_395_))
{
lean_object* v_val_479_; 
v_val_479_ = lean_ctor_get(v_fst_395_, 0);
lean_inc(v_val_479_);
v_fType_x3f_452_ = v_fst_395_;
v_val_453_ = v_val_479_;
v_j_454_ = v_snd_396_;
v___y_455_ = v___y_373_;
v___y_456_ = v___y_374_;
v___y_457_ = v___y_375_;
v___y_458_ = v___y_376_;
v___y_459_ = v___y_377_;
goto v___jp_451_;
}
else
{
if (v___x_367_ == 0)
{
v_fType_x3f_412_ = v_fst_395_;
v_j_413_ = v_snd_396_;
v___y_414_ = v___y_373_;
v___y_415_ = v___y_374_;
v___y_416_ = v___y_375_;
v___y_417_ = v___y_376_;
v___y_418_ = v___y_377_;
goto v___jp_411_;
}
else
{
uint8_t v___x_466_; 
v___x_466_ = l_Lean_Expr_hasLooseBVars(v_a_397_);
if (v___x_466_ == 0)
{
v_fType_x3f_412_ = v_fst_395_;
v_j_413_ = v_snd_396_;
v___y_414_ = v___y_373_;
v___y_415_ = v___y_374_;
v___y_416_ = v___y_375_;
v___y_417_ = v___y_376_;
v___y_418_ = v___y_377_;
goto v___jp_411_;
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; 
lean_dec(v_snd_396_);
lean_inc_ref(v_a_368_);
v___x_467_ = l_Lean_mkAppN(v_a_368_, v_fst_394_);
v___x_468_ = lean_infer_type(v___x_467_, v___y_374_, v___y_375_, v___y_376_, v___y_377_);
if (lean_ptr_tag(v___x_468_) == 0)
{
lean_object* v_a_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
v_a_469_ = lean_ctor_get(v___x_468_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_468_);
if (v_isSharedCheck_476_ == 0)
{
v___x_471_ = v___x_468_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_a_469_);
lean_dec(v___x_468_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
lean_inc(v_a_469_);
if (v_isShared_472_ == 0)
{
lean_ctor_set_tag(v___x_471_, 1);
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_469_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
v_fType_x3f_452_ = v___x_474_;
v_val_453_ = v_a_469_;
v_j_454_ = v___x_421_;
v___y_455_ = v___y_373_;
v___y_456_ = v___y_374_;
v___y_457_ = v___y_375_;
v___y_458_ = v___y_376_;
v___y_459_ = v___y_377_;
goto v___jp_451_;
}
}
}
else
{
lean_object* v_a_477_; uint8_t v_tag_478_; 
lean_dec(v___y_398_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_a_477_ = lean_ctor_get(v___x_468_, 0);
lean_inc(v_a_477_);
lean_dec_ref_known(v___x_468_, 1);
v_tag_478_ = 1;
struct lean_results_1 _res = {v_a_477_, v_tag_478_};
return _res;
}
}
}
}
v___jp_400_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_408_, 0, v___y_402_);
v___x_409_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_394_, v___y_398_, v___x_409_, v___x_408_, v___y_401_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
v___x_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_410_, 0, _res.v0);
}
v___y_380_ = v___x_410_;
goto v___jp_379_;
}
v___jp_411_:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_394_, v___y_398_, v___x_419_, v_fType_x3f_412_, v_j_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
v___x_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_420_, 0, _res.v0);
}
v___y_380_ = v___x_420_;
goto v___jp_379_;
}
v___jp_422_:
{
if (lean_ptr_tag(v_fType_425_) == 7)
{
lean_object* v_binderType_431_; lean_object* v_body_432_; lean_object* v___x_433_; 
lean_dec(v___y_423_);
v_binderType_431_ = lean_ctor_get(v_fType_425_, 1);
lean_inc_ref(v_binderType_431_);
v_body_432_ = lean_ctor_get(v_fType_425_, 2);
lean_inc_ref(v_body_432_);
lean_dec_ref_known(v_fType_425_, 3);
lean_inc(v___y_398_);
v___x_433_ = lean_infer_type(v___y_398_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
if (lean_ptr_tag(v___x_433_) == 0)
{
lean_object* v_a_434_; lean_object* v___x_435_; lean_object* v___y_436_; uint8_t v___y_437_; 
v_a_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_433_, 1);
v___x_435_ = lean_expr_instantiate_rev_range(v_binderType_431_, v_j_424_, v___x_421_, v_fst_394_);
lean_dec_ref(v_binderType_431_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_435_, v_a_434_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
if (v___y_437_ == 0)
{
uint8_t v___x_438_; 
v___x_438_ = lean_unbox(v___y_436_);
lean_dec(v___y_436_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_439_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_439_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_dec(v___y_440_);
v___y_401_ = v_j_424_;
v___y_402_ = v_body_432_;
v___y_403_ = v___y_426_;
v___y_404_ = v___y_427_;
v___y_405_ = v___y_428_;
v___y_406_ = v___y_429_;
v___y_407_ = v___y_430_;
goto v___jp_400_;
}
else
{
uint8_t v_tag_442_; 
lean_dec_ref(v_body_432_);
lean_dec(v_j_424_);
lean_dec(v___y_398_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_tag_442_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_442_};
return _res;
}
}
else
{
v___y_401_ = v_j_424_;
v___y_402_ = v_body_432_;
v___y_403_ = v___y_426_;
v___y_404_ = v___y_427_;
v___y_405_ = v___y_428_;
v___y_406_ = v___y_429_;
v___y_407_ = v___y_430_;
goto v___jp_400_;
}
}
else
{
uint8_t v_tag_443_; 
lean_dec_ref(v_body_432_);
lean_dec(v_j_424_);
lean_dec(v___y_398_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_436_, v_tag_443_};
return _res;
}
}
else
{
lean_object* v_a_444_; uint8_t v_tag_445_; 
lean_dec_ref(v_body_432_);
lean_dec_ref(v_binderType_431_);
lean_dec(v_j_424_);
lean_dec(v___y_398_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_a_444_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_444_);
lean_dec_ref_known(v___x_433_, 1);
v_tag_445_ = 1;
struct lean_results_1 _res = {v_a_444_, v_tag_445_};
return _res;
}
}
else
{
lean_object* v___x_446_; lean_object* v___y_447_; uint8_t v___y_448_; 
lean_dec_ref(v_fType_425_);
v___x_446_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_446_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
if (v___y_448_ == 0)
{
lean_object* v___x_449_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_394_, v___y_398_, v___y_447_, v___y_423_, v_j_424_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___x_449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_449_, 0, _res.v0);
}
v___y_380_ = v___x_449_;
goto v___jp_379_;
}
else
{
uint8_t v_tag_450_; 
lean_dec(v_j_424_);
lean_dec(v___y_423_);
lean_dec(v___y_398_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_tag_450_ = 1;
struct lean_results_1 _res = {v___y_447_, v_tag_450_};
return _res;
}
}
}
v___jp_451_:
{
uint8_t v___x_460_; 
v___x_460_ = l_Lean_Expr_isForall(v_val_453_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = lean_expr_instantiate_rev_range(v_val_453_, v_j_454_, v___x_421_, v_fst_394_);
lean_dec(v_j_454_);
lean_dec_ref(v_val_453_);
v___x_462_ = lean_whnf(v___x_461_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
if (lean_ptr_tag(v___x_462_) == 0)
{
lean_object* v_a_463_; 
v_a_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_a_463_);
lean_dec_ref_known(v___x_462_, 1);
v___y_423_ = v_fType_x3f_452_;
v_j_424_ = v___x_421_;
v_fType_425_ = v_a_463_;
v___y_426_ = v___y_455_;
v___y_427_ = v___y_456_;
v___y_428_ = v___y_457_;
v___y_429_ = v___y_458_;
v___y_430_ = v___y_459_;
goto v___jp_422_;
}
else
{
lean_object* v_a_464_; uint8_t v_tag_465_; 
lean_dec(v_fType_x3f_452_);
lean_dec(v___y_398_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_a_464_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_a_464_);
lean_dec_ref_known(v___x_462_, 1);
v_tag_465_ = 1;
struct lean_results_1 _res = {v_a_464_, v_tag_465_};
return _res;
}
}
else
{
v___y_423_ = v_fType_x3f_452_;
v_j_424_ = v_j_454_;
v_fType_425_ = v_val_453_;
v___y_426_ = v___y_455_;
v___y_427_ = v___y_456_;
v___y_428_ = v___y_457_;
v___y_429_ = v___y_458_;
v___y_430_ = v___y_459_;
goto v___jp_422_;
}
}
}
else
{
uint8_t v_tag_480_; 
lean_dec(v_snd_396_);
lean_dec(v_fst_395_);
lean_dec(v_fst_394_);
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_tag_480_ = 1;
struct lean_results_1 _res = {v___y_398_, v_tag_480_};
return _res;
}
}
v___jp_379_:
{
if (lean_ptr_tag(v___y_380_) == 0)
{
lean_object* v_a_381_; 
v_a_381_ = lean_ctor_get(v___y_380_, 0);
lean_inc(v_a_381_);
lean_dec_ref_known(v___y_380_, 1);
if (lean_obj_tag(v_a_381_) == 0)
{
lean_object* v_a_382_; uint8_t v_tag_383_; 
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_a_382_ = lean_ctor_get(v_a_381_, 0);
lean_inc(v_a_382_);
lean_dec_ref_known(v_a_381_, 1);
v_tag_383_ = 0;
struct lean_results_1 _res = {v_a_382_, v_tag_383_};
return _res;
}
else
{
lean_object* v_a_384_; size_t v___x_385_; size_t v___x_386_; 
v_a_384_ = lean_ctor_get(v_a_381_, 0);
lean_inc(v_a_384_);
lean_dec_ref_known(v_a_381_, 1);
v___x_385_ = ((size_t)1ULL);
v___x_386_ = lean_usize_add(v_i_371_, v___x_385_);
v_i_371_ = v___x_386_;
v_b_372_ = v_a_384_;
goto _start;
}
}
else
{
lean_object* v_a_389_; uint8_t v_tag_390_; 
lean_dec_ref(v_a_368_);
lean_dec_ref(v_a_366_);
v_a_389_ = lean_ctor_get(v___y_380_, 0);
lean_inc(v_a_389_);
lean_dec_ref_known(v___y_380_, 1);
v_tag_390_ = 1;
struct lean_results_1 _res = {v_a_389_, v_tag_390_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(lean_object* v_a_481_, uint8_t v___x_482_, lean_object* v_f_483_, lean_object* v_args_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
lean_object* v___y_491_; uint8_t v___y_492_; 
lean_inc_ref(v_f_483_);
lean_inc_ref(v_a_481_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_481_, v_f_483_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v_fType_x3f_496_; lean_object* v___y_497_; lean_object* v___y_498_; lean_object* v___y_499_; lean_object* v___y_500_; lean_object* v___y_501_; uint8_t v___x_513_; 
v___x_493_ = lean_array_get_size(v_args_484_);
v___x_494_ = lean_mk_empty_array_with_capacity(v___x_493_);
v___x_513_ = l_Lean_Expr_hasLooseBVars(v_f_483_);
lean_dec_ref(v_f_483_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; 
v___x_514_ = lean_box(0);
v_fType_x3f_496_ = v___x_514_;
v___y_497_ = v___y_485_;
v___y_498_ = v___y_486_;
v___y_499_ = v___y_487_;
v___y_500_ = v___y_488_;
v___y_501_ = v___y_489_;
goto v___jp_495_;
}
else
{
lean_object* v___x_515_; 
lean_inc(v___y_491_);
v___x_515_ = lean_infer_type(v___y_491_, v___y_486_, v___y_487_, v___y_488_, v___y_489_);
if (lean_ptr_tag(v___x_515_) == 0)
{
lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
v_a_516_ = lean_ctor_get(v___x_515_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_515_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_dec(v___x_515_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
lean_ctor_set_tag(v___x_518_, 1);
v___x_521_ = v___x_518_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_a_516_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
v_fType_x3f_496_ = v___x_521_;
v___y_497_ = v___y_485_;
v___y_498_ = v___y_486_;
v___y_499_ = v___y_487_;
v___y_500_ = v___y_488_;
v___y_501_ = v___y_489_;
goto v___jp_495_;
}
}
}
else
{
lean_dec_ref(v___x_494_);
lean_dec(v___y_491_);
lean_dec_ref(v_a_481_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_515_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_515_);
lean_dec_ref(v___x_515_);
return _res;
}
}
v___jp_495_:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; size_t v_sz_505_; size_t v___x_506_; lean_object* v___y_507_; uint8_t v___y_508_; 
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v_fType_x3f_496_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_494_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v_sz_505_ = lean_array_size(v_args_484_);
v___x_506_ = ((size_t)0ULL);
lean_inc(v___y_491_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(v_a_481_, v___x_482_, v___y_491_, v_args_484_, v_sz_505_, v___x_506_, v___x_504_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
lean_object* v_fst_509_; lean_object* v___x_510_; uint8_t v_tag_511_; 
v_fst_509_ = lean_ctor_get(v___y_507_, 0);
lean_inc(v_fst_509_);
lean_dec(v___y_507_);
v___x_510_ = l_Lean_mkAppN(v___y_491_, v_fst_509_);
lean_dec(v_fst_509_);
v_tag_511_ = 0;
struct lean_results_1 _res = {v___x_510_, v_tag_511_};
return _res;
}
else
{
uint8_t v_tag_512_; 
lean_dec(v___y_491_);
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_507_, v_tag_512_};
return _res;
}
}
}
else
{
lean_dec_ref(v_f_483_);
lean_dec_ref(v_a_481_);
struct lean_results_1 _res = {v___y_491_, v___y_492_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2(void){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1));
v___x_526_ = l_Lean_stringToMessageData(v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(lean_object* v_a_527_, lean_object* v_e_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_){
_start:
{
lean_object* v_r_536_; lean_object* v___y_537_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_555_; uint8_t v___x_557_; 
v___x_557_ = l_Lean_Expr_hasLooseBVars(v_e_528_);
if (v___x_557_ == 0)
{
uint8_t v_tag_558_; 
lean_dec_ref(v_a_527_);
v_tag_558_ = 0;
struct lean_results_1 _res = {v_e_528_, v_tag_558_};
return _res;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_st_ref_get(v_a_529_);
v___x_560_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(v___x_559_, v_e_528_);
lean_dec(v___x_559_);
if (lean_obj_tag(v___x_560_) == 1)
{
lean_object* v_val_561_; uint8_t v_tag_562_; 
lean_dec_ref(v_e_528_);
lean_dec_ref(v_a_527_);
v_val_561_ = lean_ctor_get(v___x_560_, 0);
lean_inc(v_val_561_);
lean_dec_ref_known(v___x_560_, 1);
v_tag_562_ = 0;
struct lean_results_1 _res = {v_val_561_, v_tag_562_};
return _res;
}
else
{
lean_dec(v___x_560_);
switch(lean_ptr_tag(v_e_528_))
{
case 0:
{
v_r_536_ = v_a_527_;
v___y_537_ = v_a_529_;
goto v___jp_535_;
}
case 5:
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = l_Lean_Expr_getAppFn(v_e_528_);
v___x_564_ = l_Lean_Expr_isApp(v_e_528_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(v_a_527_, v___x_557_, v___x_563_, v___x_565_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___x_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_566_, 0, _res.v0);
}
v___y_555_ = v___x_566_;
goto v___jp_554_;
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = l_Lean_Expr_getAppNumArgs(v_e_528_);
v___x_568_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_567_, v_e_528_);
lean_dec(v___x_567_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(v_a_527_, v___x_557_, v___x_563_, v___x_568_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___x_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_569_, 0, _res.v0);
}
lean_dec_ref(v___x_568_);
v___y_555_ = v___x_569_;
goto v___jp_554_;
}
}
case 10:
{
lean_object* v_data_570_; lean_object* v_expr_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
v_data_570_ = lean_ctor_get(v_e_528_, 0);
v_expr_571_ = lean_ctor_get(v_e_528_, 1);
lean_inc_ref(v_expr_571_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_527_, v_expr_571_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v___x_574_; 
lean_inc(v_data_570_);
v___x_574_ = l_Lean_Expr_mdata___override(v_data_570_, v___y_572_);
v_r_536_ = v___x_574_;
v___y_537_ = v_a_529_;
goto v___jp_535_;
}
else
{
lean_dec_ref_known(v_e_528_, 2);
struct lean_results_1 _res = {v___y_572_, v___y_573_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_575_; lean_object* v_idx_576_; lean_object* v_struct_577_; lean_object* v___y_578_; uint8_t v___y_579_; 
v_typeName_575_ = lean_ctor_get(v_e_528_, 0);
v_idx_576_ = lean_ctor_get(v_e_528_, 1);
v_struct_577_ = lean_ctor_get(v_e_528_, 2);
lean_inc_ref(v_struct_577_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_527_, v_struct_577_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
lean_object* v___y_580_; uint8_t v___y_581_; 
lean_inc(v___y_578_);
lean_inc(v_idx_576_);
lean_inc(v_typeName_575_);
{
struct lean_results_1 _res = l_Lean_Meta_checkProj(v_typeName_575_, v_idx_576_, v___y_578_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
if (v___y_581_ == 0)
{
lean_object* v___x_582_; 
lean_dec(v___y_580_);
lean_inc(v_idx_576_);
lean_inc(v_typeName_575_);
v___x_582_ = l_Lean_Expr_proj___override(v_typeName_575_, v_idx_576_, v___y_578_);
v_r_536_ = v___x_582_;
v___y_537_ = v_a_529_;
goto v___jp_535_;
}
else
{
uint8_t v_tag_583_; 
lean_dec(v___y_578_);
lean_dec_ref_known(v_e_528_, 3);
v_tag_583_ = 1;
struct lean_results_1 _res = {v___y_580_, v_tag_583_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_528_, 3);
struct lean_results_1 _res = {v___y_578_, v___y_579_};
return _res;
}
}
case 6:
{
v___y_543_ = v_a_529_;
v___y_544_ = v_a_530_;
v___y_545_ = v_a_531_;
v___y_546_ = v_a_532_;
v___y_547_ = v_a_533_;
goto v___jp_542_;
}
case 7:
{
v___y_543_ = v_a_529_;
v___y_544_ = v_a_530_;
v___y_545_ = v_a_531_;
v___y_546_ = v_a_532_;
v___y_547_ = v_a_533_;
goto v___jp_542_;
}
case 8:
{
lean_object* v___x_584_; uint8_t v___x_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
v___x_584_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0));
v___x_585_ = 0;
lean_inc_ref(v_e_528_);
lean_inc_ref(v_a_527_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_527_, v___x_584_, v___x_585_, v_e_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
lean_object* v___x_588_; 
lean_dec(v___y_586_);
v___x_588_ = lean_expr_instantiate1(v_e_528_, v_a_527_);
lean_dec_ref(v_a_527_);
v_r_536_ = v___x_588_;
v___y_537_ = v_a_529_;
goto v___jp_535_;
}
else
{
uint8_t v_tag_589_; 
lean_dec_ref_known(v_e_528_, 4);
lean_dec_ref(v_a_527_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_589_};
return _res;
}
}
default: 
{
lean_object* v___x_590_; lean_object* v___y_591_; uint8_t v___y_592_; 
lean_dec_ref(v_a_527_);
v___x_590_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_590_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
if (v___y_592_ == 0)
{
v_r_536_ = v___y_591_;
v___y_537_ = v_a_529_;
goto v___jp_535_;
}
else
{
lean_dec_ref(v_e_528_);
struct lean_results_1 _res = {v___y_591_, v___y_592_};
return _res;
}
}
}
}
}
v___jp_535_:
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v_tag_541_; 
v___x_538_ = lean_st_ref_take(v___y_537_);
lean_inc_ref(v_r_536_);
v___x_539_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(v___x_538_, v_e_528_, v_r_536_);
v___x_540_ = lean_st_ref_put(v___y_537_, v___x_539_);
v_tag_541_ = 0;
struct lean_results_1 _res = {v_r_536_, v_tag_541_};
return _res;
}
v___jp_542_:
{
lean_object* v___x_548_; uint8_t v___x_549_; lean_object* v___y_550_; uint8_t v___y_551_; 
v___x_548_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0));
v___x_549_ = 0;
lean_inc_ref(v_e_528_);
lean_inc_ref(v_a_527_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_527_, v___x_548_, v___x_549_, v_e_528_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
v___y_550_ = _res.v0;
v___y_551_ = _res.v1;
}
if (v___y_551_ == 0)
{
lean_object* v___x_552_; 
lean_dec(v___y_550_);
v___x_552_ = lean_expr_instantiate1(v_e_528_, v_a_527_);
lean_dec_ref(v_a_527_);
v_r_536_ = v___x_552_;
v___y_537_ = v___y_543_;
goto v___jp_535_;
}
else
{
uint8_t v_tag_553_; 
lean_dec_ref(v_e_528_);
lean_dec_ref(v_a_527_);
v_tag_553_ = 1;
struct lean_results_1 _res = {v___y_550_, v_tag_553_};
return _res;
}
}
v___jp_554_:
{
if (lean_ptr_tag(v___y_555_) == 0)
{
lean_object* v_a_556_; 
v_a_556_ = lean_ctor_get(v___y_555_, 0);
lean_inc(v_a_556_);
lean_dec_ref_known(v___y_555_, 1);
v_r_536_ = v_a_556_;
v___y_537_ = v_a_529_;
goto v___jp_535_;
}
else
{
lean_dec_ref(v_e_528_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_555_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_555_);
lean_dec_ref(v___y_555_);
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3(void){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2));
v___x_595_ = l_Lean_stringToMessageData(v___x_594_);
return v___x_595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(lean_object* v_a_596_, lean_object* v_xs_597_, uint8_t v_isType_598_, lean_object* v_e_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_){
_start:
{
lean_object* v___y_607_; lean_object* v___y_608_; uint8_t v___y_609_; lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v_n_620_; lean_object* v_d_621_; lean_object* v_b_622_; uint8_t v_bi_623_; lean_object* v___y_624_; lean_object* v___y_625_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; 
switch(lean_ptr_tag(v_e_599_))
{
case 6:
{
lean_object* v_binderName_636_; lean_object* v_binderType_637_; lean_object* v_body_638_; uint8_t v_binderInfo_639_; 
v_binderName_636_ = lean_ctor_get(v_e_599_, 0);
v_binderType_637_ = lean_ctor_get(v_e_599_, 1);
v_body_638_ = lean_ctor_get(v_e_599_, 2);
v_binderInfo_639_ = lean_ctor_get_uint8(v_e_599_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_638_);
lean_inc_ref(v_binderType_637_);
lean_inc(v_binderName_636_);
v_n_620_ = v_binderName_636_;
v_d_621_ = v_binderType_637_;
v_b_622_ = v_body_638_;
v_bi_623_ = v_binderInfo_639_;
v___y_624_ = v_a_600_;
v___y_625_ = v_a_601_;
v___y_626_ = v_a_602_;
v___y_627_ = v_a_603_;
v___y_628_ = v_a_604_;
goto v___jp_619_;
}
case 7:
{
lean_object* v_binderName_640_; lean_object* v_binderType_641_; lean_object* v_body_642_; uint8_t v_binderInfo_643_; 
v_binderName_640_ = lean_ctor_get(v_e_599_, 0);
v_binderType_641_ = lean_ctor_get(v_e_599_, 1);
v_body_642_ = lean_ctor_get(v_e_599_, 2);
v_binderInfo_643_ = lean_ctor_get_uint8(v_e_599_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_642_);
lean_inc_ref(v_binderType_641_);
lean_inc(v_binderName_640_);
v_n_620_ = v_binderName_640_;
v_d_621_ = v_binderType_641_;
v_b_622_ = v_body_642_;
v_bi_623_ = v_binderInfo_643_;
v___y_624_ = v_a_600_;
v___y_625_ = v_a_601_;
v___y_626_ = v_a_602_;
v___y_627_ = v_a_603_;
v___y_628_ = v_a_604_;
goto v___jp_619_;
}
case 8:
{
lean_object* v_declName_644_; lean_object* v_type_645_; lean_object* v_value_646_; lean_object* v_body_647_; uint8_t v_nondep_648_; lean_object* v___x_649_; lean_object* v___f_650_; lean_object* v_t_651_; lean_object* v_v_652_; lean_object* v___y_654_; lean_object* v___y_655_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; uint8_t v___x_666_; 
v_declName_644_ = lean_ctor_get(v_e_599_, 0);
lean_inc(v_declName_644_);
v_type_645_ = lean_ctor_get(v_e_599_, 1);
lean_inc_ref(v_type_645_);
v_value_646_ = lean_ctor_get(v_e_599_, 2);
lean_inc_ref(v_value_646_);
v_body_647_ = lean_ctor_get(v_e_599_, 3);
lean_inc_ref(v_body_647_);
v_nondep_648_ = lean_ctor_get_uint8(v_e_599_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_599_, 4);
v___x_649_ = lean_box(v_isType_598_);
lean_inc_ref(v_xs_597_);
v___f_650_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1___boxed), 11, 4);
lean_closure_set(v___f_650_, 0, v_xs_597_);
lean_closure_set(v___f_650_, 1, v_a_596_);
lean_closure_set(v___f_650_, 2, v___x_649_);
lean_closure_set(v___f_650_, 3, v_body_647_);
v_t_651_ = lean_expr_instantiate_rev(v_type_645_, v_xs_597_);
lean_dec_ref(v_type_645_);
v_v_652_ = lean_expr_instantiate_rev(v_value_646_, v_xs_597_);
lean_dec_ref(v_xs_597_);
lean_dec_ref(v_value_646_);
v___x_666_ = l_Lean_Expr_hasLooseBVars(v_t_651_);
if (v___x_666_ == 0)
{
uint8_t v___x_667_; 
v___x_667_ = l_Lean_Expr_hasLooseBVars(v_v_652_);
if (v___x_667_ == 0)
{
v___y_654_ = v_a_600_;
v___y_655_ = v_a_601_;
v___y_656_ = v_a_602_;
v___y_657_ = v_a_603_;
v___y_658_ = v_a_604_;
goto v___jp_653_;
}
else
{
goto v___jp_662_;
}
}
else
{
goto v___jp_662_;
}
v___jp_653_:
{
uint8_t v___x_659_; 
v___x_659_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(v_declName_644_, v_t_651_, v_v_652_, v___f_650_, v_nondep_648_, v___x_659_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
}
v___jp_662_:
{
lean_object* v___x_663_; lean_object* v___y_664_; uint8_t v___y_665_; 
v___x_663_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_663_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_dec(v___y_664_);
v___y_654_ = v_a_600_;
v___y_655_ = v_a_601_;
v___y_656_ = v_a_602_;
v___y_657_ = v_a_603_;
v___y_658_ = v_a_604_;
goto v___jp_653_;
}
else
{
lean_dec_ref(v_v_652_);
lean_dec_ref(v_t_651_);
lean_dec_ref(v___f_650_);
lean_dec(v_declName_644_);
struct lean_results_1 _res = {v___y_664_, v___y_665_};
return _res;
}
}
}
default: 
{
lean_object* v___x_668_; lean_object* v___y_669_; uint8_t v___y_670_; 
v___x_668_ = lean_expr_instantiate_rev(v_e_599_, v_xs_597_);
lean_dec_ref(v_xs_597_);
lean_dec_ref(v_e_599_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_596_, v___x_668_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
v___y_669_ = _res.v0;
v___y_670_ = _res.v1;
}
if (v___y_670_ == 0)
{
if (v_isType_598_ == 0)
{
lean_object* v___x_671_; uint8_t v_tag_672_; 
lean_dec(v___y_669_);
v___x_671_ = lean_box(0);
v_tag_672_ = 0;
struct lean_results_1 _res = {v___x_671_, v_tag_672_};
return _res;
}
else
{
lean_object* v___x_673_; 
v___x_673_ = lean_infer_type(v___y_669_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
if (lean_ptr_tag(v___x_673_) == 0)
{
lean_object* v_a_674_; lean_object* v___x_675_; 
v_a_674_ = lean_ctor_get(v___x_673_, 0);
lean_inc(v_a_674_);
lean_dec_ref_known(v___x_673_, 1);
v___x_675_ = lean_whnf(v_a_674_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
if (lean_ptr_tag(v___x_675_) == 0)
{
lean_object* v_a_676_; uint8_t v___x_677_; 
v_a_676_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_a_676_);
lean_dec_ref_known(v___x_675_, 1);
v___x_677_ = l_Lean_Expr_isSort(v_a_676_);
lean_dec(v_a_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; 
v___x_678_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_678_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
}
else
{
lean_object* v___x_681_; uint8_t v_tag_682_; 
v___x_681_ = lean_box(0);
v_tag_682_ = 0;
struct lean_results_1 _res = {v___x_681_, v_tag_682_};
return _res;
}
}
else
{
lean_object* v_a_683_; uint8_t v_tag_684_; 
v_a_683_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v___x_675_, 1);
v_tag_684_ = 1;
struct lean_results_1 _res = {v_a_683_, v_tag_684_};
return _res;
}
}
else
{
lean_object* v_a_685_; uint8_t v_tag_686_; 
v_a_685_ = lean_ctor_get(v___x_673_, 0);
lean_inc(v_a_685_);
lean_dec_ref_known(v___x_673_, 1);
v_tag_686_ = 1;
struct lean_results_1 _res = {v_a_685_, v_tag_686_};
return _res;
}
}
}
else
{
uint8_t v_tag_687_; 
v_tag_687_ = 1;
struct lean_results_1 _res = {v___y_669_, v_tag_687_};
return _res;
}
}
}
v___jp_606_:
{
uint8_t v___x_616_; 
v___x_616_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(v___y_607_, v___y_609_, v___y_608_, v___y_610_, v___x_616_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
}
v___jp_619_:
{
lean_object* v___x_629_; lean_object* v___f_630_; lean_object* v_d_631_; uint8_t v___x_632_; 
v___x_629_ = lean_box(v_isType_598_);
lean_inc_ref(v_xs_597_);
v___f_630_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0___boxed), 12, 5);
lean_closure_set(v___f_630_, 0, v_xs_597_);
lean_closure_set(v___f_630_, 1, v___x_629_);
lean_closure_set(v___f_630_, 2, v_e_599_);
lean_closure_set(v___f_630_, 3, v_a_596_);
lean_closure_set(v___f_630_, 4, v_b_622_);
v_d_631_ = lean_expr_instantiate_rev(v_d_621_, v_xs_597_);
lean_dec_ref(v_xs_597_);
lean_dec_ref(v_d_621_);
v___x_632_ = l_Lean_Expr_hasLooseBVars(v_d_631_);
if (v___x_632_ == 0)
{
v___y_607_ = v_n_620_;
v___y_608_ = v_d_631_;
v___y_609_ = v_bi_623_;
v___y_610_ = v___f_630_;
v___y_611_ = v___y_624_;
v___y_612_ = v___y_625_;
v___y_613_ = v___y_626_;
v___y_614_ = v___y_627_;
v___y_615_ = v___y_628_;
goto v___jp_606_;
}
else
{
lean_object* v___x_633_; lean_object* v___y_634_; uint8_t v___y_635_; 
v___x_633_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_633_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v___y_634_ = _res.v0;
v___y_635_ = _res.v1;
}
if (v___y_635_ == 0)
{
lean_dec(v___y_634_);
v___y_607_ = v_n_620_;
v___y_608_ = v_d_631_;
v___y_609_ = v_bi_623_;
v___y_610_ = v___f_630_;
v___y_611_ = v___y_624_;
v___y_612_ = v___y_625_;
v___y_613_ = v___y_626_;
v___y_614_ = v___y_627_;
v___y_615_ = v___y_628_;
goto v___jp_606_;
}
else
{
lean_dec_ref(v_d_631_);
lean_dec_ref(v___f_630_);
lean_dec(v_n_620_);
struct lean_results_1 _res = {v___y_634_, v___y_635_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1(lean_object* v_xs_688_, lean_object* v_a_689_, uint8_t v_isType_690_, lean_object* v_body_691_, lean_object* v_x_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = lean_array_push(v_xs_688_, v_x_692_);
return l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_689_, v___x_699_, v_isType_690_, v_body_691_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0___boxed(lean_object* v_a_702_, lean_object* v___x_703_, lean_object* v_f_704_, lean_object* v_args_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
uint8_t v___x_12687__boxed_712_; lean_object* v_res_713_; 
v___x_12687__boxed_712_ = lean_unbox(v___x_703_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(v_a_702_, v___x_12687__boxed_712_, v_f_704_, v_args_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___y_706_);
lean_dec_ref(v_args_705_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___boxed(lean_object* v_a_714_, lean_object* v_xs_715_, lean_object* v_isType_716_, lean_object* v_e_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_){
_start:
{
uint8_t v_isType_boxed_724_; lean_object* v_res_725_; 
v_isType_boxed_724_ = lean_unbox(v_isType_716_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_714_, v_xs_715_, v_isType_boxed_724_, v_e_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_, v_a_722_);
v_res_725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_725_, 0, _res.v0);
}
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
lean_dec(v_a_720_);
lean_dec_ref(v_a_719_);
lean_dec(v_a_718_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___boxed(lean_object* v_a_726_, lean_object* v_e_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_726_, v_e_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec(v_a_730_);
lean_dec_ref(v_a_729_);
lean_dec(v_a_728_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___boxed(lean_object* v_a_735_, lean_object* v___x_736_, lean_object* v_a_737_, lean_object* v_as_738_, lean_object* v_sz_739_, lean_object* v_i_740_, lean_object* v_b_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
uint8_t v___x_12885__boxed_748_; size_t v_sz_boxed_749_; size_t v_i_boxed_750_; lean_object* v_res_751_; 
v___x_12885__boxed_748_ = lean_unbox(v___x_736_);
v_sz_boxed_749_ = lean_unbox_usize(v_sz_739_);
lean_dec(v_sz_739_);
v_i_boxed_750_ = lean_unbox_usize(v_i_740_);
lean_dec(v_i_740_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(v_a_735_, v___x_12885__boxed_748_, v_a_737_, v_as_738_, v_sz_boxed_749_, v_i_boxed_750_, v_b_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_);
v_res_751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_751_, 0, _res.v0);
}
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v_as_738_);
return v_res_751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5(lean_object* v_00_u03b1_752_, lean_object* v_name_753_, uint8_t v_bi_754_, lean_object* v_type_755_, lean_object* v_k_756_, uint8_t v_kind_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(v_name_753_, v_bi_754_, v_type_755_, v_k_756_, v_kind_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___boxed(lean_object* v_00_u03b1_766_, lean_object* v_name_767_, lean_object* v_bi_768_, lean_object* v_type_769_, lean_object* v_k_770_, lean_object* v_kind_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
uint8_t v_bi_boxed_778_; uint8_t v_kind_boxed_779_; lean_object* v_res_780_; 
v_bi_boxed_778_ = lean_unbox(v_bi_768_);
v_kind_boxed_779_ = lean_unbox(v_kind_771_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5(v_00_u03b1_766_, v_name_767_, v_bi_boxed_778_, v_type_769_, v_k_770_, v_kind_boxed_779_, v___y_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v_res_780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_780_, 0, _res.v0);
}
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
lean_dec(v___y_772_);
return v_res_780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6(lean_object* v_00_u03b1_781_, lean_object* v_name_782_, lean_object* v_type_783_, lean_object* v_val_784_, lean_object* v_k_785_, uint8_t v_nondep_786_, uint8_t v_kind_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(v_name_782_, v_type_783_, v_val_784_, v_k_785_, v_nondep_786_, v_kind_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___boxed(lean_object* v_00_u03b1_796_, lean_object* v_name_797_, lean_object* v_type_798_, lean_object* v_val_799_, lean_object* v_k_800_, lean_object* v_nondep_801_, lean_object* v_kind_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
uint8_t v_nondep_boxed_809_; uint8_t v_kind_boxed_810_; lean_object* v_res_811_; 
v_nondep_boxed_809_ = lean_unbox(v_nondep_801_);
v_kind_boxed_810_ = lean_unbox(v_kind_802_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6(v_00_u03b1_796_, v_name_797_, v_type_798_, v_val_799_, v_k_800_, v_nondep_boxed_809_, v_kind_boxed_810_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec(v___y_805_);
lean_dec_ref(v___y_804_);
lean_dec(v___y_803_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0(lean_object* v_00_u03b2_812_, lean_object* v_m_813_, lean_object* v_a_814_, lean_object* v_b_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(v_m_813_, v_a_814_, v_b_815_);
return v___x_816_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1(lean_object* v_00_u03b1_817_, lean_object* v_msg_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v_msg_818_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___boxed(lean_object* v_00_u03b1_827_, lean_object* v_msg_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
lean_object* v_res_835_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1(v_00_u03b1_827_, v_msg_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_);
v_res_835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_835_, 0, _res.v0);
}
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec(v___y_829_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3(lean_object* v_00_u03b2_836_, lean_object* v_m_837_, lean_object* v_a_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(v_m_837_, v_a_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___boxed(lean_object* v_00_u03b2_840_, lean_object* v_m_841_, lean_object* v_a_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3(v_00_u03b2_840_, v_m_841_, v_a_842_);
lean_dec_ref(v_a_842_);
lean_dec_ref(v_m_841_);
return v_res_843_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0(lean_object* v_00_u03b2_844_, lean_object* v_a_845_, lean_object* v_x_846_){
_start:
{
uint8_t v___x_847_; 
v___x_847_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(v_a_845_, v_x_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_848_, lean_object* v_a_849_, lean_object* v_x_850_){
_start:
{
uint8_t v_res_851_; lean_object* v_r_852_; 
v_res_851_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0(v_00_u03b2_848_, v_a_849_, v_x_850_);
lean_dec(v_x_850_);
lean_dec_ref(v_a_849_);
v_r_852_ = lean_box(v_res_851_);
return v_r_852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1(lean_object* v_00_u03b2_853_, lean_object* v_data_854_){
_start:
{
lean_object* v___x_855_; 
v___x_855_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(v_data_854_);
return v___x_855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2(lean_object* v_00_u03b2_856_, lean_object* v_a_857_, lean_object* v_b_858_, lean_object* v_x_859_){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(v_a_857_, v_b_858_, v_x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7(lean_object* v_00_u03b2_861_, lean_object* v_a_862_, lean_object* v_x_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(v_a_862_, v_x_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___boxed(lean_object* v_00_u03b2_865_, lean_object* v_a_866_, lean_object* v_x_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7(v_00_u03b2_865_, v_a_866_, v_x_867_);
lean_dec(v_x_867_);
lean_dec_ref(v_a_866_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_869_, lean_object* v_i_870_, lean_object* v_source_871_, lean_object* v_target_872_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(v_i_870_, v_source_871_, v_target_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10(lean_object* v_00_u03b2_874_, lean_object* v_x_875_, lean_object* v_x_876_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(v_x_875_, v_x_876_);
return v___x_877_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0(void){
_start:
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_878_ = lean_box(0);
v___x_879_ = lean_unsigned_to_nat(16u);
v___x_880_ = lean_mk_array(v___x_879_, v___x_878_);
return v___x_880_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_881_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0);
v___x_882_ = lean_unsigned_to_nat(0u);
v___x_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_882_);
lean_ctor_set(v___x_883_, 1, v___x_881_);
return v___x_883_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0(lean_object* v_eAbst_884_, lean_object* v_a_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___y_894_; uint8_t v___y_895_; 
v___x_891_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1);
v___x_892_ = lean_box(0);
v___x_893_ = lean_st_mk_ref(v___x_891_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_885_, v_eAbst_884_, v___x_893_, v___y_886_, v___y_887_, v___y_888_, v___y_889_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
if (v___y_895_ == 0)
{
lean_object* v___x_896_; uint8_t v_tag_897_; 
lean_dec(v___y_894_);
v___x_896_ = lean_st_ref_get(v___x_893_);
lean_dec(v___x_893_);
lean_dec(v___x_896_);
v_tag_897_ = 0;
struct lean_results_1 _res = {v___x_892_, v_tag_897_};
return _res;
}
else
{
uint8_t v_tag_898_; 
lean_dec(v___x_893_);
v_tag_898_ = 1;
struct lean_results_1 _res = {v___y_894_, v_tag_898_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___boxed(lean_object* v_eAbst_899_, lean_object* v_a_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_res_906_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0(v_eAbst_899_, v_a_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
return v_res_906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0(lean_object* v_k_907_, lean_object* v_b_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v___x_914_; 
lean_inc(v___y_912_);
lean_inc_ref(v___y_911_);
lean_inc(v___y_910_);
lean_inc_ref(v___y_909_);
v___x_914_ = lean_apply_6(v_k_907_, v_b_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_914_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_914_);
lean_dec_ref(v___x_914_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_915_, lean_object* v_b_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_res_922_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0(v_k_915_, v_b_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v_res_922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_922_, 0, _res.v0);
}
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
return v_res_922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(lean_object* v_name_923_, uint8_t v_bi_924_, lean_object* v_type_925_, lean_object* v_k_926_, uint8_t v_kind_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
lean_object* v___f_933_; lean_object* v___y_934_; uint8_t v___y_935_; 
v___f_933_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_933_, 0, v_k_926_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_923_, v_bi_924_, v_type_925_, v___f_933_, v_kind_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
if (v___y_935_ == 0)
{
uint8_t v_tag_936_; 
v_tag_936_ = 0;
struct lean_results_1 _res = {v___y_934_, v_tag_936_};
return _res;
}
else
{
uint8_t v_tag_937_; 
v_tag_937_ = 1;
struct lean_results_1 _res = {v___y_934_, v_tag_937_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_name_938_, lean_object* v_bi_939_, lean_object* v_type_940_, lean_object* v_k_941_, lean_object* v_kind_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
uint8_t v_bi_boxed_948_; uint8_t v_kind_boxed_949_; lean_object* v_res_950_; 
v_bi_boxed_948_ = lean_unbox(v_bi_939_);
v_kind_boxed_949_ = lean_unbox(v_kind_942_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(v_name_938_, v_bi_boxed_948_, v_type_940_, v_k_941_, v_kind_boxed_949_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
v_res_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_950_, 0, _res.v0);
}
lean_dec(v___y_946_);
lean_dec_ref(v___y_945_);
lean_dec(v___y_944_);
lean_dec_ref(v___y_943_);
return v_res_950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(lean_object* v_name_951_, lean_object* v_type_952_, lean_object* v_k_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
uint8_t v___x_959_; uint8_t v___x_960_; 
v___x_959_ = 0;
v___x_960_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(v_name_951_, v___x_959_, v_type_952_, v_k_953_, v___x_960_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg___boxed(lean_object* v_name_963_, lean_object* v_type_964_, lean_object* v_k_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
lean_object* v_res_971_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v_name_963_, v_type_964_, v_k_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_);
v_res_971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_971_, 0, _res.v0);
}
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
return v_res_971_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(lean_object* v_00_u03b1_975_, lean_object* v_eAbst_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
lean_object* v___f_982_; lean_object* v___y_983_; uint8_t v___y_984_; 
v___f_982_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___boxed), 7, 1);
lean_closure_set(v___f_982_, 0, v_eAbst_976_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_978_, v_a_980_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
if (v___y_984_ == 0)
{
lean_object* v___y_986_; lean_object* v___x_1000_; uint8_t v_transparency_1001_; uint8_t v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1000_ = l_Lean_Meta_Context_config(v_a_977_);
v_transparency_1001_ = lean_ctor_get_uint8(v___x_1000_, 9);
lean_dec_ref(v___x_1000_);
v___x_1002_ = 0;
v___x_1003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1));
v___x_1004_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1001_, v___x_1002_);
if (v___x_1004_ == 0)
{
lean_object* v_keyedConfig_1005_; uint8_t v_trackZetaDelta_1006_; lean_object* v_zetaDeltaSet_1007_; lean_object* v_lctx_1008_; lean_object* v_localInstances_1009_; lean_object* v_defEqCtx_x3f_1010_; lean_object* v_synthPendingDepth_1011_; lean_object* v_customCanUnfoldPredicate_x3f_1012_; uint8_t v_univApprox_1013_; uint8_t v_inTypeClassResolution_1014_; uint8_t v_cacheInferType_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v_keyedConfig_1005_ = lean_ctor_get(v_a_977_, 0);
v_trackZetaDelta_1006_ = lean_ctor_get_uint8(v_a_977_, sizeof(void*)*7);
v_zetaDeltaSet_1007_ = lean_ctor_get(v_a_977_, 1);
v_lctx_1008_ = lean_ctor_get(v_a_977_, 2);
v_localInstances_1009_ = lean_ctor_get(v_a_977_, 3);
v_defEqCtx_x3f_1010_ = lean_ctor_get(v_a_977_, 4);
v_synthPendingDepth_1011_ = lean_ctor_get(v_a_977_, 5);
v_customCanUnfoldPredicate_x3f_1012_ = lean_ctor_get(v_a_977_, 6);
v_univApprox_1013_ = lean_ctor_get_uint8(v_a_977_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1014_ = lean_ctor_get_uint8(v_a_977_, sizeof(void*)*7 + 2);
v_cacheInferType_1015_ = lean_ctor_get_uint8(v_a_977_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1005_);
v___x_1016_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1002_, v_keyedConfig_1005_);
lean_inc(v_customCanUnfoldPredicate_x3f_1012_);
lean_inc(v_synthPendingDepth_1011_);
lean_inc(v_defEqCtx_x3f_1010_);
lean_inc_ref(v_localInstances_1009_);
lean_inc_ref(v_lctx_1008_);
lean_inc(v_zetaDeltaSet_1007_);
v___x_1017_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
lean_ctor_set(v___x_1017_, 1, v_zetaDeltaSet_1007_);
lean_ctor_set(v___x_1017_, 2, v_lctx_1008_);
lean_ctor_set(v___x_1017_, 3, v_localInstances_1009_);
lean_ctor_set(v___x_1017_, 4, v_defEqCtx_x3f_1010_);
lean_ctor_set(v___x_1017_, 5, v_synthPendingDepth_1011_);
lean_ctor_set(v___x_1017_, 6, v_customCanUnfoldPredicate_x3f_1012_);
lean_ctor_set_uint8(v___x_1017_, sizeof(void*)*7, v_trackZetaDelta_1006_);
lean_ctor_set_uint8(v___x_1017_, sizeof(void*)*7 + 1, v_univApprox_1013_);
lean_ctor_set_uint8(v___x_1017_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1014_);
lean_ctor_set_uint8(v___x_1017_, sizeof(void*)*7 + 3, v_cacheInferType_1015_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v___x_1003_, v_00_u03b1_975_, v___f_982_, v___x_1017_, v_a_978_, v_a_979_, v_a_980_);
v___x_1018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1018_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1017_, 7);
v___y_986_ = v___x_1018_;
goto v___jp_985_;
}
else
{
lean_object* v___x_1019_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v___x_1003_, v_00_u03b1_975_, v___f_982_, v_a_977_, v_a_978_, v_a_979_, v_a_980_);
v___x_1019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1019_, 0, _res.v0);
}
v___y_986_ = v___x_1019_;
goto v___jp_985_;
}
v___jp_985_:
{
if (lean_ptr_tag(v___y_986_) == 0)
{
uint8_t v___x_987_; uint8_t v_tag_988_; lean_object* v___x_989_; 
lean_dec_ref_known(v___y_986_, 1);
lean_dec(v___y_983_);
v___x_987_ = 1;
v_tag_988_ = 0;
v___x_989_ = lean_box(v___x_987_);
struct lean_results_1 _res = {v___x_989_, v_tag_988_};
return _res;
}
else
{
lean_object* v_a_990_; uint8_t v___x_991_; 
v_a_990_ = lean_ctor_get(v___y_986_, 0);
lean_inc(v_a_990_);
lean_dec_ref_known(v___y_986_, 1);
v___x_991_ = l_Lean_Exception_isInterrupt(v_a_990_);
if (v___x_991_ == 0)
{
uint8_t v___x_992_; 
lean_inc(v_a_990_);
v___x_992_ = l_Lean_Exception_isRuntime(v_a_990_);
if (v___x_992_ == 0)
{
lean_object* v___y_993_; uint8_t v___y_994_; 
lean_dec(v_a_990_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_983_, v_a_978_, v_a_980_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
if (v___y_994_ == 0)
{
uint8_t v_tag_995_; lean_object* v___x_996_; 
lean_dec(v___y_993_);
v_tag_995_ = 0;
v___x_996_ = lean_box(v___x_992_);
struct lean_results_1 _res = {v___x_996_, v_tag_995_};
return _res;
}
else
{
uint8_t v_tag_997_; 
v_tag_997_ = 1;
struct lean_results_1 _res = {v___y_993_, v_tag_997_};
return _res;
}
}
else
{
uint8_t v_tag_998_; 
lean_dec(v___y_983_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v_a_990_, v_tag_998_};
return _res;
}
}
else
{
uint8_t v_tag_999_; 
lean_dec(v___y_983_);
v_tag_999_ = 1;
struct lean_results_1 _res = {v_a_990_, v_tag_999_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1020_; 
lean_dec_ref(v___f_982_);
lean_dec_ref(v_00_u03b1_975_);
v_tag_1020_ = 1;
struct lean_results_1 _res = {v___y_983_, v_tag_1020_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___boxed(lean_object* v_00_u03b1_1021_, lean_object* v_eAbst_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v_res_1028_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(v_00_u03b1_1021_, v_eAbst_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_);
v_res_1028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1028_, 0, _res.v0);
}
lean_dec(v_a_1026_);
lean_dec_ref(v_a_1025_);
lean_dec(v_a_1024_);
lean_dec_ref(v_a_1023_);
return v_res_1028_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0(lean_object* v_00_u03b1_1029_, lean_object* v_name_1030_, uint8_t v_bi_1031_, lean_object* v_type_1032_, lean_object* v_k_1033_, uint8_t v_kind_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(v_name_1030_, v_bi_1031_, v_type_1032_, v_k_1033_, v_kind_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1042_, lean_object* v_name_1043_, lean_object* v_bi_1044_, lean_object* v_type_1045_, lean_object* v_k_1046_, lean_object* v_kind_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
uint8_t v_bi_boxed_1053_; uint8_t v_kind_boxed_1054_; lean_object* v_res_1055_; 
v_bi_boxed_1053_ = lean_unbox(v_bi_1044_);
v_kind_boxed_1054_ = lean_unbox(v_kind_1047_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0(v_00_u03b1_1042_, v_name_1043_, v_bi_boxed_1053_, v_type_1045_, v_k_1046_, v_kind_boxed_1054_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
v_res_1055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1055_, 0, _res.v0);
}
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
lean_dec(v___y_1049_);
lean_dec_ref(v___y_1048_);
return v_res_1055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0(lean_object* v_00_u03b1_1056_, lean_object* v_name_1057_, lean_object* v_type_1058_, lean_object* v_k_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v_name_1057_, v_type_1058_, v_k_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___boxed(lean_object* v_00_u03b1_1067_, lean_object* v_name_1068_, lean_object* v_type_1069_, lean_object* v_k_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v_res_1076_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0(v_00_u03b1_1067_, v_name_1068_, v_type_1069_, v_k_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
v_res_1076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1076_, 0, _res.v0);
}
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(lean_object* v_e_1077_, lean_object* v___y_1078_){
_start:
{
uint8_t v___x_1080_; 
v___x_1080_ = l_Lean_Expr_hasMVar(v_e_1077_);
if (v___x_1080_ == 0)
{
uint8_t v_tag_1081_; 
v_tag_1081_ = 0;
struct lean_results_1 _res = {v_e_1077_, v_tag_1081_};
return _res;
}
else
{
lean_object* v___x_1082_; lean_object* v_mctx_1083_; lean_object* v___x_1084_; lean_object* v_fst_1085_; lean_object* v_snd_1086_; lean_object* v___x_1087_; lean_object* v_cache_1088_; lean_object* v_zetaDeltaFVarIds_1089_; lean_object* v_postponed_1090_; lean_object* v_diag_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1100_; 
v___x_1082_ = lean_st_ref_get(v___y_1078_);
v_mctx_1083_ = lean_ctor_get(v___x_1082_, 0);
lean_inc_ref(v_mctx_1083_);
lean_dec(v___x_1082_);
v___x_1084_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1077_, v_mctx_1083_);
v_fst_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_fst_1085_);
v_snd_1086_ = lean_ctor_get(v___x_1084_, 1);
lean_inc(v_snd_1086_);
lean_dec_ref(v___x_1084_);
v___x_1087_ = lean_st_ref_take(v___y_1078_);
v_cache_1088_ = lean_ctor_get(v___x_1087_, 1);
v_zetaDeltaFVarIds_1089_ = lean_ctor_get(v___x_1087_, 2);
v_postponed_1090_ = lean_ctor_get(v___x_1087_, 3);
v_diag_1091_ = lean_ctor_get(v___x_1087_, 4);
v_isSharedCheck_1100_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; 
v_unused_1101_ = lean_ctor_get(v___x_1087_, 0);
lean_dec(v_unused_1101_);
v___x_1093_ = v___x_1087_;
v_isShared_1094_ = v_isSharedCheck_1100_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_diag_1091_);
lean_inc(v_postponed_1090_);
lean_inc(v_zetaDeltaFVarIds_1089_);
lean_inc(v_cache_1088_);
lean_dec(v___x_1087_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1100_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1096_; 
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 0, v_snd_1086_);
v___x_1096_ = v___x_1093_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_snd_1086_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_cache_1088_);
lean_ctor_set(v_reuseFailAlloc_1099_, 2, v_zetaDeltaFVarIds_1089_);
lean_ctor_set(v_reuseFailAlloc_1099_, 3, v_postponed_1090_);
lean_ctor_set(v_reuseFailAlloc_1099_, 4, v_diag_1091_);
v___x_1096_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___x_1097_; uint8_t v_tag_1098_; 
v___x_1097_ = lean_st_ref_put(v___y_1078_, v___x_1096_);
v_tag_1098_ = 0;
struct lean_results_1 _res = {v_fst_1085_, v_tag_1098_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg___boxed(lean_object* v_e_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_e_1102_, v___y_1103_);
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
lean_dec(v___y_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1(lean_object* v_e_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_e_1106_, v___y_1108_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___boxed(lean_object* v_e_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1(v_e_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
lean_dec(v___y_1116_);
lean_dec_ref(v___y_1115_);
return v_res_1120_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(lean_object* v_opts_1121_, lean_object* v_opt_1122_){
_start:
{
lean_object* v_name_1123_; lean_object* v_defValue_1124_; lean_object* v_map_1125_; lean_object* v___x_1126_; 
v_name_1123_ = lean_ctor_get(v_opt_1122_, 0);
v_defValue_1124_ = lean_ctor_get(v_opt_1122_, 1);
v_map_1125_ = lean_ctor_get(v_opts_1121_, 0);
v___x_1126_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1125_, v_name_1123_);
if (!lean_is_scalar(v___x_1126_))
{
lean_object* v_val_1128_; 
v_val_1128_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_val_1128_);
lean_dec_ref_known(v___x_1126_, 1);
if (lean_obj_tag(v_val_1128_) == 1)
{
uint8_t v_v_1129_; 
v_v_1129_ = lean_ctor_get_uint8(v_val_1128_, 0);
lean_dec_ref_known(v_val_1128_, 0);
return v_v_1129_;
}
else
{
uint8_t v___x_1130_; 
lean_dec(v_val_1128_);
v___x_1130_ = lean_unbox(v_defValue_1124_);
return v___x_1130_;
}
}
else
{
uint8_t v___x_1127_; 
v___x_1127_ = lean_unbox(v_defValue_1124_);
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7___boxed(lean_object* v_opts_1131_, lean_object* v_opt_1132_){
_start:
{
uint8_t v_res_1133_; lean_object* v_r_1134_; 
v_res_1133_ = l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(v_opts_1131_, v_opt_1132_);
lean_dec_ref(v_opt_1132_);
lean_dec_ref(v_opts_1131_);
v_r_1134_ = lean_box(v_res_1133_);
return v_r_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(lean_object* v_mvarId_1135_, lean_object* v_x_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v___y_1142_; uint8_t v___y_1143_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1135_, v_x_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
uint8_t v_tag_1144_; 
v_tag_1144_ = 0;
struct lean_results_1 _res = {v___y_1142_, v_tag_1144_};
return _res;
}
else
{
uint8_t v_tag_1145_; 
v_tag_1145_ = 1;
struct lean_results_1 _res = {v___y_1142_, v_tag_1145_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg___boxed(lean_object* v_mvarId_1146_, lean_object* v_x_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(v_mvarId_1146_, v_x_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
return v_res_1153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8(lean_object* v_00_u03b1_1154_, lean_object* v_mvarId_1155_, lean_object* v_x_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(v_mvarId_1155_, v_x_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___boxed(lean_object* v_00_u03b1_1164_, lean_object* v_mvarId_1165_, lean_object* v_x_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8(v_00_u03b1_1164_, v_mvarId_1165_, v_x_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
v_res_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1172_, 0, _res.v0);
}
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
return v_res_1172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rewrite___lam__0(lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1181_ = lean_expr_instantiate1(v_a_1173_, v_a_1175_);
v___x_1182_ = lean_infer_type(v___x_1181_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_);
if (lean_ptr_tag(v___x_1182_) == 0)
{
lean_object* v_a_1183_; 
v_a_1183_ = lean_ctor_get(v___x_1182_, 0);
lean_inc(v_a_1183_);
lean_dec_ref_known(v___x_1182_, 1);
return l_Lean_Meta_isExprDefEq(v_a_1183_, v_a_1174_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_);
}
else
{
lean_object* v_a_1186_; uint8_t v_tag_1187_; 
lean_dec_ref(v_a_1174_);
v_a_1186_ = lean_ctor_get(v___x_1182_, 0);
lean_inc(v_a_1186_);
lean_dec_ref_known(v___x_1182_, 1);
v_tag_1187_ = 1;
struct lean_results_1 _res = {v_a_1186_, v_tag_1187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__0___boxed(lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_res_1196_; 
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite___lam__0(v_a_1188_, v_a_1189_, v_a_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec_ref(v_a_1190_);
lean_dec_ref(v_a_1188_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(size_t v_sz_1197_, size_t v_i_1198_, lean_object* v_bs_1199_){
_start:
{
uint8_t v___x_1200_; 
v___x_1200_ = lean_usize_dec_lt(v_i_1198_, v_sz_1197_);
if (v___x_1200_ == 0)
{
return v_bs_1199_;
}
else
{
lean_object* v_v_1201_; lean_object* v___x_1202_; lean_object* v_bs_x27_1203_; lean_object* v___x_1204_; size_t v___x_1205_; size_t v___x_1206_; lean_object* v___x_1207_; 
v_v_1201_ = lean_array_uget(v_bs_1199_, v_i_1198_);
v___x_1202_ = lean_unsigned_to_nat(0u);
v_bs_x27_1203_ = lean_array_uset(v_bs_1199_, v_i_1198_, v___x_1202_);
v___x_1204_ = l_Lean_Expr_mvarId_x21(v_v_1201_);
lean_dec(v_v_1201_);
v___x_1205_ = ((size_t)1ULL);
v___x_1206_ = lean_usize_add(v_i_1198_, v___x_1205_);
v___x_1207_ = lean_array_uset(v_bs_x27_1203_, v_i_1198_, v___x_1204_);
v_i_1198_ = v___x_1206_;
v_bs_1199_ = v___x_1207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3___boxed(lean_object* v_sz_1209_, lean_object* v_i_1210_, lean_object* v_bs_1211_){
_start:
{
size_t v_sz_boxed_1212_; size_t v_i_boxed_1213_; lean_object* v_res_1214_; 
v_sz_boxed_1212_ = lean_unbox_usize(v_sz_1209_);
lean_dec(v_sz_1209_);
v_i_boxed_1213_ = lean_unbox_usize(v_i_1210_);
lean_dec(v_i_1210_);
v_res_1214_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(v_sz_boxed_1212_, v_i_boxed_1213_, v_bs_1211_);
return v_res_1214_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(lean_object* v_keys_1215_, lean_object* v_k_1216_, uint8_t v_miss_1217_, size_t v_i_1218_){
_start:
{
size_t v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = lean_array_size(v_keys_1215_);
v___x_1220_ = lean_usize_dec_lt(v_i_1218_, v___x_1219_);
if (v___x_1220_ == 0)
{
return v_miss_1217_;
}
else
{
lean_object* v_key_1221_; uint8_t v___x_1222_; 
v_key_1221_ = lean_array_uget_borrowed(v_keys_1215_, v_i_1218_);
v___x_1222_ = l_Lean_instBEqMVarId_beq(v_k_1216_, v_key_1221_);
if (v___x_1222_ == 0)
{
size_t v___x_1223_; size_t v___x_1224_; 
v___x_1223_ = ((size_t)1ULL);
v___x_1224_ = lean_usize_add(v_i_1218_, v___x_1223_);
v_i_1218_ = v___x_1224_;
goto _start;
}
else
{
return v___x_1222_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg___boxed(lean_object* v_keys_1226_, lean_object* v_k_1227_, lean_object* v_miss_1228_, lean_object* v_i_1229_){
_start:
{
uint8_t v_miss_boxed_1230_; size_t v_i_boxed_1231_; uint8_t v_res_1232_; lean_object* v_r_1233_; 
v_miss_boxed_1230_ = lean_unbox(v_miss_1228_);
v_i_boxed_1231_ = lean_unbox_usize(v_i_1229_);
lean_dec(v_i_1229_);
v_res_1232_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(v_keys_1226_, v_k_1227_, v_miss_boxed_1230_, v_i_boxed_1231_);
lean_dec(v_k_1227_);
lean_dec_ref(v_keys_1226_);
v_r_1233_ = lean_box(v_res_1232_);
return v_r_1233_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(lean_object* v_x_1234_, size_t v_x_1235_, lean_object* v_x_1236_){
_start:
{
if (lean_ptr_tag(v_x_1234_) == 0)
{
lean_object* v_es_1237_; lean_object* v___x_1238_; size_t v___x_1239_; size_t v___x_1240_; lean_object* v_j_1241_; lean_object* v___x_1242_; 
v_es_1237_ = lean_ctor_get(v_x_1234_, 0);
v___x_1238_ = lean_box(2);
v___x_1239_ = ((size_t)31ULL);
v___x_1240_ = lean_usize_land(v_x_1235_, v___x_1239_);
v_j_1241_ = lean_usize_to_nat(v___x_1240_);
v___x_1242_ = lean_array_get_borrowed(v___x_1238_, v_es_1237_, v_j_1241_);
lean_dec(v_j_1241_);
switch(lean_obj_tag(v___x_1242_))
{
case 0:
{
lean_object* v_key_1243_; uint8_t v___x_1244_; 
v_key_1243_ = lean_ctor_get(v___x_1242_, 0);
v___x_1244_ = l_Lean_instBEqMVarId_beq(v_x_1236_, v_key_1243_);
return v___x_1244_;
}
case 1:
{
lean_object* v_node_1245_; size_t v___x_1246_; size_t v___x_1247_; 
v_node_1245_ = lean_ctor_get(v___x_1242_, 0);
v___x_1246_ = ((size_t)5ULL);
v___x_1247_ = lean_usize_shift_right(v_x_1235_, v___x_1246_);
v_x_1234_ = v_node_1245_;
v_x_1235_ = v___x_1247_;
goto _start;
}
case 2:
{
uint8_t v___x_1249_; 
v___x_1249_ = 0;
return v___x_1249_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1250_; uint8_t v___x_1251_; size_t v_i_1252_; uint8_t v___x_1253_; 
v_ks_1250_ = lean_ctor_get(v_x_1234_, 0);
v___x_1251_ = 0;
v_i_1252_ = ((size_t)0ULL);
v___x_1253_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(v_ks_1250_, v_x_1236_, v___x_1251_, v_i_1252_);
return v___x_1253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_1254_, lean_object* v_x_1255_, lean_object* v_x_1256_){
_start:
{
size_t v_x_16677__boxed_1257_; uint8_t v_res_1258_; lean_object* v_r_1259_; 
v_x_16677__boxed_1257_ = lean_unbox_usize(v_x_1255_);
lean_dec(v_x_1255_);
v_res_1258_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(v_x_1254_, v_x_16677__boxed_1257_, v_x_1256_);
lean_dec(v_x_1256_);
lean_dec_ref(v_x_1254_);
v_r_1259_ = lean_box(v_res_1258_);
return v_r_1259_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(lean_object* v_x_1260_, lean_object* v_x_1261_){
_start:
{
uint64_t v___x_1262_; size_t v___x_1263_; uint8_t v___x_1264_; 
v___x_1262_ = l_Lean_instHashableMVarId_hash(v_x_1261_);
v___x_1263_ = lean_uint64_to_usize(v___x_1262_);
v___x_1264_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(v_x_1260_, v___x_1263_, v_x_1261_);
return v___x_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg___boxed(lean_object* v_x_1265_, lean_object* v_x_1266_){
_start:
{
uint8_t v_res_1267_; lean_object* v_r_1268_; 
v_res_1267_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(v_x_1265_, v_x_1266_);
lean_dec(v_x_1266_);
lean_dec_ref(v_x_1265_);
v_r_1268_ = lean_box(v_res_1267_);
return v_r_1268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(lean_object* v_mvarId_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v___x_1272_; lean_object* v_mctx_1273_; lean_object* v_eAssignment_1274_; uint8_t v___x_1275_; uint8_t v_tag_1276_; lean_object* v___x_1277_; 
v___x_1272_ = lean_st_ref_get(v___y_1270_);
v_mctx_1273_ = lean_ctor_get(v___x_1272_, 0);
lean_inc_ref(v_mctx_1273_);
lean_dec(v___x_1272_);
v_eAssignment_1274_ = lean_ctor_get(v_mctx_1273_, 8);
lean_inc_ref(v_eAssignment_1274_);
lean_dec_ref(v_mctx_1273_);
v___x_1275_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(v_eAssignment_1274_, v_mvarId_1269_);
lean_dec_ref(v_eAssignment_1274_);
v_tag_1276_ = 0;
v___x_1277_ = lean_box(v___x_1275_);
struct lean_results_1 _res = {v___x_1277_, v_tag_1276_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg___boxed(lean_object* v_mvarId_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
lean_object* v_res_1281_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(v_mvarId_1278_, v___y_1279_);
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
lean_dec(v___y_1279_);
lean_dec(v_mvarId_1278_);
return v_res_1281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(lean_object* v_as_1282_, size_t v_i_1283_, size_t v_stop_1284_, lean_object* v_b_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
lean_object* v_a_1292_; uint8_t v___x_1297_; 
v___x_1297_ = lean_usize_dec_eq(v_i_1283_, v_stop_1284_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v___x_1298_ = lean_array_uget_borrowed(v_as_1282_, v_i_1283_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(v___x_1298_, v___y_1287_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
uint8_t v___x_1301_; 
v___x_1301_ = lean_unbox(v___y_1299_);
lean_dec(v___y_1299_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1302_; 
lean_inc(v___x_1298_);
v___x_1302_ = lean_array_push(v_b_1285_, v___x_1298_);
v_a_1292_ = v___x_1302_;
goto v___jp_1291_;
}
else
{
v_a_1292_ = v_b_1285_;
goto v___jp_1291_;
}
}
else
{
uint8_t v_tag_1303_; 
lean_dec_ref(v_b_1285_);
v_tag_1303_ = 1;
struct lean_results_1 _res = {v___y_1299_, v_tag_1303_};
return _res;
}
}
else
{
uint8_t v_tag_1304_; 
v_tag_1304_ = 0;
struct lean_results_1 _res = {v_b_1285_, v_tag_1304_};
return _res;
}
v___jp_1291_:
{
size_t v___x_1293_; size_t v___x_1294_; 
v___x_1293_ = ((size_t)1ULL);
v___x_1294_ = lean_usize_add(v_i_1283_, v___x_1293_);
v_i_1283_ = v___x_1294_;
v_b_1285_ = v_a_1292_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6___boxed(lean_object* v_as_1305_, lean_object* v_i_1306_, lean_object* v_stop_1307_, lean_object* v_b_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
size_t v_i_boxed_1314_; size_t v_stop_boxed_1315_; lean_object* v_res_1316_; 
v_i_boxed_1314_ = lean_unbox_usize(v_i_1306_);
lean_dec(v_i_1306_);
v_stop_boxed_1315_ = lean_unbox_usize(v_stop_1307_);
lean_dec(v_stop_1307_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(v_as_1305_, v_i_boxed_1314_, v_stop_boxed_1315_, v_b_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
v_res_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1316_, 0, _res.v0);
}
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
lean_dec_ref(v_as_1305_);
return v_res_1316_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(lean_object* v_a_1317_, lean_object* v_as_1318_, size_t v_i_1319_, size_t v_stop_1320_){
_start:
{
uint8_t v___x_1321_; 
v___x_1321_ = lean_usize_dec_eq(v_i_1319_, v_stop_1320_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = lean_array_uget_borrowed(v_as_1318_, v_i_1319_);
v___x_1323_ = l_Lean_instBEqMVarId_beq(v_a_1317_, v___x_1322_);
if (v___x_1323_ == 0)
{
size_t v___x_1324_; size_t v___x_1325_; 
v___x_1324_ = ((size_t)1ULL);
v___x_1325_ = lean_usize_add(v_i_1319_, v___x_1324_);
v_i_1319_ = v___x_1325_;
goto _start;
}
else
{
return v___x_1323_;
}
}
else
{
uint8_t v___x_1327_; 
v___x_1327_ = 0;
return v___x_1327_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5___boxed(lean_object* v_a_1328_, lean_object* v_as_1329_, lean_object* v_i_1330_, lean_object* v_stop_1331_){
_start:
{
size_t v_i_boxed_1332_; size_t v_stop_boxed_1333_; uint8_t v_res_1334_; lean_object* v_r_1335_; 
v_i_boxed_1332_ = lean_unbox_usize(v_i_1330_);
lean_dec(v_i_1330_);
v_stop_boxed_1333_ = lean_unbox_usize(v_stop_1331_);
lean_dec(v_stop_1331_);
v_res_1334_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(v_a_1328_, v_as_1329_, v_i_boxed_1332_, v_stop_boxed_1333_);
lean_dec_ref(v_as_1329_);
lean_dec(v_a_1328_);
v_r_1335_ = lean_box(v_res_1334_);
return v_r_1335_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(lean_object* v_as_1336_, lean_object* v_a_1337_){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v___x_1338_ = lean_unsigned_to_nat(0u);
v___x_1339_ = lean_array_get_size(v_as_1336_);
v___x_1340_ = lean_nat_dec_lt(v___x_1338_, v___x_1339_);
if (v___x_1340_ == 0)
{
return v___x_1340_;
}
else
{
size_t v___x_1341_; size_t v___x_1342_; uint8_t v___x_1343_; 
v___x_1341_ = ((size_t)0ULL);
v___x_1342_ = lean_usize_of_nat(v___x_1339_);
v___x_1343_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(v_a_1337_, v_as_1336_, v___x_1341_, v___x_1342_);
return v___x_1343_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_MVarId_rewrite_spec__4___boxed(lean_object* v_as_1344_, lean_object* v_a_1345_){
_start:
{
uint8_t v_res_1346_; lean_object* v_r_1347_; 
v_res_1346_ = l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(v_as_1344_, v_a_1345_);
lean_dec(v_a_1345_);
lean_dec_ref(v_as_1344_);
v_r_1347_ = lean_box(v_res_1346_);
return v_r_1347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(lean_object* v_a_1348_, lean_object* v_as_1349_, size_t v_i_1350_, size_t v_stop_1351_, lean_object* v_b_1352_){
_start:
{
lean_object* v___y_1354_; uint8_t v___x_1358_; 
v___x_1358_ = lean_usize_dec_eq(v_i_1350_, v_stop_1351_);
if (v___x_1358_ == 0)
{
lean_object* v___x_1359_; uint8_t v___x_1360_; 
v___x_1359_ = lean_array_uget_borrowed(v_as_1349_, v_i_1350_);
v___x_1360_ = l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(v_a_1348_, v___x_1359_);
if (v___x_1360_ == 0)
{
lean_object* v___x_1361_; 
lean_inc(v___x_1359_);
v___x_1361_ = lean_array_push(v_b_1352_, v___x_1359_);
v___y_1354_ = v___x_1361_;
goto v___jp_1353_;
}
else
{
v___y_1354_ = v_b_1352_;
goto v___jp_1353_;
}
}
else
{
return v_b_1352_;
}
v___jp_1353_:
{
size_t v___x_1355_; size_t v___x_1356_; 
v___x_1355_ = ((size_t)1ULL);
v___x_1356_ = lean_usize_add(v_i_1350_, v___x_1355_);
v_i_1350_ = v___x_1356_;
v_b_1352_ = v___y_1354_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5___boxed(lean_object* v_a_1362_, lean_object* v_as_1363_, lean_object* v_i_1364_, lean_object* v_stop_1365_, lean_object* v_b_1366_){
_start:
{
size_t v_i_boxed_1367_; size_t v_stop_boxed_1368_; lean_object* v_res_1369_; 
v_i_boxed_1367_ = lean_unbox_usize(v_i_1364_);
lean_dec(v_i_1364_);
v_stop_boxed_1368_ = lean_unbox_usize(v_stop_1365_);
lean_dec(v_stop_1365_);
v_res_1369_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(v_a_1362_, v_as_1363_, v_i_boxed_1367_, v_stop_boxed_1368_, v_b_1366_);
lean_dec_ref(v_as_1363_);
lean_dec_ref(v_a_1362_);
return v_res_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(lean_object* v_msg_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_ref_1376_; lean_object* v___y_1377_; uint8_t v___y_1378_; lean_object* v___x_1379_; uint8_t v_tag_1380_; 
v_ref_1376_ = lean_ctor_get(v___y_1373_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(v_msg_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1377_ = _res.v0;
v___y_1378_ = _res.v1;
}
lean_inc(v_ref_1376_);
v___x_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1379_, 0, v_ref_1376_);
lean_ctor_set(v___x_1379_, 1, v___y_1377_);
v_tag_1380_ = 1;
struct lean_results_1 _res = {v___x_1379_, v_tag_1380_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg___boxed(lean_object* v_msg_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v_res_1387_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v_msg_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
v_res_1387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1387_, 0, _res.v0);
}
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
return v_res_1387_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1389_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__0));
v___x_1390_ = l_Lean_stringToMessageData(v___x_1389_);
return v___x_1390_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1392_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__2));
v___x_1393_ = l_Lean_stringToMessageData(v___x_1392_);
return v___x_1393_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__8(void){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; 
v___x_1400_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__7));
v___x_1401_ = l_Lean_stringToMessageData(v___x_1400_);
return v___x_1401_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__10(void){
_start:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1403_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__9));
v___x_1404_ = l_Lean_stringToMessageData(v___x_1403_);
return v___x_1404_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__12(void){
_start:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1406_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__11));
v___x_1407_ = l_Lean_stringToMessageData(v___x_1406_);
return v___x_1407_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__14(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__13));
v___x_1410_ = l_Lean_stringToMessageData(v___x_1409_);
return v___x_1410_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__16(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1412_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__15));
v___x_1413_ = l_Lean_stringToMessageData(v___x_1412_);
return v___x_1413_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__18(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__17));
v___x_1416_ = l_Lean_stringToMessageData(v___x_1415_);
return v___x_1416_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__20(void){
_start:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__19));
v___x_1419_ = l_Lean_stringToMessageData(v___x_1418_);
return v___x_1419_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__25(void){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__24));
v___x_1427_ = l_Lean_stringToMessageData(v___x_1426_);
return v___x_1427_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__29(void){
_start:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__28));
v___x_1433_ = l_Lean_stringToMessageData(v___x_1432_);
return v___x_1433_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__31(void){
_start:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1435_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__30));
v___x_1436_ = l_Lean_stringToMessageData(v___x_1435_);
return v___x_1436_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__33(void){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__32));
v___x_1439_ = l_Lean_stringToMessageData(v___x_1438_);
return v___x_1439_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__35(void){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1441_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__34));
v___x_1442_ = l_Lean_stringToMessageData(v___x_1441_);
return v___x_1442_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__37(void){
_start:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__36));
v___x_1445_ = l_Lean_stringToMessageData(v___x_1444_);
return v___x_1445_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__44(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1454_ = lean_box(0);
v___x_1455_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__43));
v___x_1456_ = l_Lean_mkConst(v___x_1455_, v___x_1454_);
return v___x_1456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rewrite___lam__1(lean_object* v_mvarId_1457_, lean_object* v___x_1458_, lean_object* v_heq_1459_, lean_object* v_e_1460_, lean_object* v_config_1461_, uint8_t v_symm_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1489_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1497_; uint8_t v___y_1498_; 
lean_inc(v___x_1458_);
lean_inc(v_mvarId_1457_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1457_, v___x_1458_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
if (v___y_1498_ == 0)
{
lean_object* v___x_1499_; 
lean_dec(v___y_1497_);
lean_inc_ref(v_heq_1459_);
v___x_1499_ = lean_infer_type(v_heq_1459_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
if (lean_ptr_tag(v___x_1499_) == 0)
{
lean_object* v_a_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1879_; 
v_a_1500_ = lean_ctor_get(v___x_1499_, 0);
v_isSharedCheck_1879_ = !lean_is_exclusive(v___x_1499_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1502_ = v___x_1499_;
v_isShared_1503_ = v_isSharedCheck_1879_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_a_1500_);
lean_dec(v___x_1499_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1879_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___y_1504_; uint8_t v___y_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_a_1500_, v___y_1464_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
v___x_1506_ = lean_box(0);
v___x_1507_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v___y_1504_, v___x_1506_, v___x_1507_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
lean_object* v_snd_1510_; lean_object* v_fst_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1877_; 
v_snd_1510_ = lean_ctor_get(v___y_1508_, 1);
v_fst_1511_ = lean_ctor_get(v___y_1508_, 0);
v_isSharedCheck_1877_ = !lean_is_exclusive(v___y_1508_);
if (v_isSharedCheck_1877_ == 0)
{
v___x_1513_ = v___y_1508_;
v_isShared_1514_ = v_isSharedCheck_1877_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_snd_1510_);
lean_inc(v_fst_1511_);
lean_dec(v___y_1508_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1877_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v_fst_1515_; lean_object* v_snd_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1876_; 
v_fst_1515_ = lean_ctor_get(v_snd_1510_, 0);
v_snd_1516_ = lean_ctor_get(v_snd_1510_, 1);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_snd_1510_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1518_ = v_snd_1510_;
v_isShared_1519_ = v_isSharedCheck_1876_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_snd_1516_);
lean_inc(v_fst_1515_);
lean_dec(v_snd_1510_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1876_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___y_1521_; size_t v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v_a_1529_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1546_; lean_object* v___y_1547_; uint8_t v___y_1548_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1568_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1600_; lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; lean_object* v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1650_; lean_object* v_a_1651_; lean_object* v___y_1687_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v_eNew_1694_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v___y_1697_; lean_object* v___y_1698_; lean_object* v___y_1714_; lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___y_1720_; lean_object* v___y_1721_; lean_object* v___y_1722_; lean_object* v___y_1723_; lean_object* v___y_1732_; lean_object* v___y_1733_; lean_object* v___y_1734_; lean_object* v___y_1735_; lean_object* v___y_1736_; lean_object* v___y_1737_; lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1813_; lean_object* v_heq_1814_; lean_object* v_heqType_1815_; lean_object* v_lhs_1816_; lean_object* v_rhs_1817_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v_heq_1835_; lean_object* v_heqType_1836_; lean_object* v___y_1837_; lean_object* v___y_1838_; lean_object* v___y_1839_; lean_object* v___y_1840_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; uint8_t v___x_1867_; 
lean_inc_ref(v_heq_1459_);
v___x_1864_ = l_Lean_mkAppN(v_heq_1459_, v_fst_1511_);
v___x_1865_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__41));
v___x_1866_ = lean_unsigned_to_nat(2u);
v___x_1867_ = l_Lean_Expr_isAppOfArity(v_snd_1516_, v___x_1865_, v___x_1866_);
if (v___x_1867_ == 0)
{
v_heq_1835_ = v___x_1864_;
v_heqType_1836_ = v_snd_1516_;
v___y_1837_ = v___y_1463_;
v___y_1838_ = v___y_1464_;
v___y_1839_ = v___y_1465_;
v___y_1840_ = v___y_1466_;
goto v___jp_1834_;
}
else
{
lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___y_1871_; uint8_t v___y_1872_; 
v___x_1868_ = l_Lean_Expr_appFn_x21(v_snd_1516_);
v___x_1869_ = l_Lean_Expr_appArg_x21(v___x_1868_);
lean_dec_ref(v___x_1868_);
v___x_1870_ = l_Lean_Expr_appArg_x21(v_snd_1516_);
lean_dec(v_snd_1516_);
lean_inc_ref(v___x_1870_);
lean_inc_ref(v___x_1869_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1869_, v___x_1870_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v___y_1871_ = _res.v0;
v___y_1872_ = _res.v1;
}
if (v___y_1872_ == 0)
{
lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1873_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__44, &l_Lean_MVarId_rewrite___lam__1___closed__44_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__44);
v___x_1874_ = l_Lean_mkApp3(v___x_1873_, v___x_1869_, v___x_1870_, v___x_1864_);
v_heq_1835_ = v___x_1874_;
v_heqType_1836_ = v___y_1871_;
v___y_1837_ = v___y_1463_;
v___y_1838_ = v___y_1464_;
v___y_1839_ = v___y_1465_;
v___y_1840_ = v___y_1466_;
goto v___jp_1834_;
}
else
{
uint8_t v_tag_1875_; 
lean_dec_ref(v___x_1870_);
lean_dec_ref(v___x_1869_);
lean_dec_ref(v___x_1864_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1875_ = 1;
struct lean_results_1 _res = {v___y_1871_, v_tag_1875_};
return _res;
}
}
v___jp_1520_:
{
lean_object* v___y_1530_; uint8_t v___y_1531_; 
{
struct lean_results_1 _res = l_Lean_Meta_appendParentTag(v_mvarId_1457_, v_fst_1511_, v_fst_1515_, v___y_1525_, v___y_1528_, v___y_1523_, v___y_1527_);
v___y_1530_ = _res.v0;
v___y_1531_ = _res.v1;
}
lean_dec(v_fst_1515_);
lean_dec(v_fst_1511_);
if (v___y_1531_ == 0)
{
lean_object* v___y_1532_; uint8_t v___y_1533_; 
lean_dec(v___y_1530_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVarsNoDelayed(v_heq_1459_, v___y_1525_, v___y_1528_, v___y_1523_, v___y_1527_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1534_ = lean_array_get_size(v___y_1532_);
v___x_1535_ = lean_mk_empty_array_with_capacity(v___y_1521_);
v___x_1536_ = lean_nat_dec_lt(v___y_1521_, v___x_1534_);
if (v___x_1536_ == 0)
{
lean_dec(v___y_1532_);
v___y_1489_ = v_a_1529_;
v___y_1490_ = v___y_1524_;
v___y_1491_ = v___y_1526_;
v___y_1492_ = v___x_1535_;
goto v___jp_1488_;
}
else
{
size_t v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = lean_usize_of_nat(v___x_1534_);
v___x_1538_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(v_a_1529_, v___y_1532_, v___y_1522_, v___x_1537_, v___x_1535_);
lean_dec(v___y_1532_);
v___y_1489_ = v_a_1529_;
v___y_1490_ = v___y_1524_;
v___y_1491_ = v___y_1526_;
v___y_1492_ = v___x_1538_;
goto v___jp_1488_;
}
}
else
{
uint8_t v_tag_1539_; 
lean_dec_ref(v_a_1529_);
lean_dec_ref(v___y_1526_);
lean_dec_ref(v___y_1524_);
v_tag_1539_ = 1;
struct lean_results_1 _res = {v___y_1532_, v_tag_1539_};
return _res;
}
}
else
{
uint8_t v_tag_1540_; 
lean_dec_ref(v_a_1529_);
lean_dec_ref(v___y_1526_);
lean_dec_ref(v___y_1524_);
lean_dec_ref(v_heq_1459_);
v_tag_1540_ = 1;
struct lean_results_1 _res = {v___y_1530_, v_tag_1540_};
return _res;
}
}
v___jp_1541_:
{
uint8_t v___x_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; 
v___x_1549_ = 0;
lean_inc(v_fst_1515_);
lean_inc(v_mvarId_1457_);
{
struct lean_results_1 _res = l_Lean_Meta_postprocessAppMVars(v___x_1458_, v_mvarId_1457_, v_fst_1511_, v_fst_1515_, v___y_1548_, v___x_1549_, v___y_1544_, v___y_1547_, v___y_1542_, v___y_1546_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
size_t v_sz_1552_; size_t v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
lean_dec(v___y_1550_);
v_sz_1552_ = lean_array_size(v_fst_1511_);
v___x_1553_ = ((size_t)0ULL);
lean_inc(v_fst_1511_);
v___x_1554_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(v_sz_1552_, v___x_1553_, v_fst_1511_);
v___x_1555_ = lean_unsigned_to_nat(0u);
v___x_1556_ = lean_array_get_size(v___x_1554_);
v___x_1557_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__4));
v___x_1558_ = lean_nat_dec_lt(v___x_1555_, v___x_1556_);
if (v___x_1558_ == 0)
{
lean_dec_ref(v___x_1554_);
v___y_1521_ = v___x_1555_;
v___y_1522_ = v___x_1553_;
v___y_1523_ = v___y_1542_;
v___y_1524_ = v___y_1543_;
v___y_1525_ = v___y_1544_;
v___y_1526_ = v___y_1545_;
v___y_1527_ = v___y_1546_;
v___y_1528_ = v___y_1547_;
v_a_1529_ = v___x_1557_;
goto v___jp_1520_;
}
else
{
size_t v___x_1559_; lean_object* v___y_1560_; uint8_t v___y_1561_; 
v___x_1559_ = lean_usize_of_nat(v___x_1556_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(v___x_1554_, v___x_1553_, v___x_1559_, v___x_1557_, v___y_1544_, v___y_1547_, v___y_1542_, v___y_1546_);
v___y_1560_ = _res.v0;
v___y_1561_ = _res.v1;
}
lean_dec_ref(v___x_1554_);
if (v___y_1561_ == 0)
{
v___y_1521_ = v___x_1555_;
v___y_1522_ = v___x_1553_;
v___y_1523_ = v___y_1542_;
v___y_1524_ = v___y_1543_;
v___y_1525_ = v___y_1544_;
v___y_1526_ = v___y_1545_;
v___y_1527_ = v___y_1546_;
v___y_1528_ = v___y_1547_;
v_a_1529_ = v___y_1560_;
goto v___jp_1520_;
}
else
{
uint8_t v_tag_1562_; 
lean_dec_ref(v___y_1545_);
lean_dec_ref(v___y_1543_);
lean_dec(v_fst_1515_);
lean_dec(v_fst_1511_);
lean_dec_ref(v_heq_1459_);
lean_dec(v_mvarId_1457_);
v_tag_1562_ = 1;
struct lean_results_1 _res = {v___y_1560_, v_tag_1562_};
return _res;
}
}
}
else
{
uint8_t v_tag_1563_; 
lean_dec_ref(v___y_1545_);
lean_dec_ref(v___y_1543_);
lean_dec(v_fst_1515_);
lean_dec(v_fst_1511_);
lean_dec_ref(v_heq_1459_);
lean_dec(v_mvarId_1457_);
v_tag_1563_ = 1;
struct lean_results_1 _res = {v___y_1550_, v_tag_1563_};
return _res;
}
}
v___jp_1564_:
{
lean_object* v___y_1576_; uint8_t v___y_1577_; 
lean_inc_ref(v___y_1571_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_);
v___y_1576_ = _res.v0;
v___y_1577_ = _res.v1;
}
if (v___y_1577_ == 0)
{
lean_object* v___y_1578_; uint8_t v___y_1579_; 
lean_inc_ref(v___y_1565_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_1565_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
if (v___y_1579_ == 0)
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1583_; 
v___x_1580_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__6));
v___x_1581_ = lean_box(0);
if (v_isShared_1519_ == 0)
{
lean_ctor_set_tag(v___x_1518_, 1);
lean_ctor_set(v___x_1518_, 1, v___x_1581_);
lean_ctor_set(v___x_1518_, 0, v___y_1578_);
v___x_1583_ = v___x_1518_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___y_1578_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v___x_1581_);
v___x_1583_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1585_; 
if (v_isShared_1514_ == 0)
{
lean_ctor_set_tag(v___x_1513_, 1);
lean_ctor_set(v___x_1513_, 1, v___x_1583_);
lean_ctor_set(v___x_1513_, 0, v___y_1576_);
v___x_1585_ = v___x_1513_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___y_1576_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v___x_1583_);
v___x_1585_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1586_ = l_Lean_Expr_const___override(v___x_1580_, v___x_1585_);
v___x_1587_ = l_Lean_mkApp6(v___x_1586_, v___y_1571_, v___y_1565_, v___y_1569_, v___y_1568_, v___y_1567_, v___y_1566_);
v___x_1588_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1574_);
v___x_1589_ = l_Lean_Meta_tactic_skipAssignedInstances;
v___x_1590_ = l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(v___x_1588_, v___x_1589_);
lean_dec_ref(v___x_1588_);
if (v___x_1590_ == 0)
{
uint8_t v___x_1591_; 
v___x_1591_ = 1;
v___y_1542_ = v___y_1574_;
v___y_1543_ = v___x_1587_;
v___y_1544_ = v___y_1572_;
v___y_1545_ = v___y_1570_;
v___y_1546_ = v___y_1575_;
v___y_1547_ = v___y_1573_;
v___y_1548_ = v___x_1591_;
goto v___jp_1541_;
}
else
{
uint8_t v___x_1592_; 
v___x_1592_ = 0;
v___y_1542_ = v___y_1574_;
v___y_1543_ = v___x_1587_;
v___y_1544_ = v___y_1572_;
v___y_1545_ = v___y_1570_;
v___y_1546_ = v___y_1575_;
v___y_1547_ = v___y_1573_;
v___y_1548_ = v___x_1592_;
goto v___jp_1541_;
}
}
}
}
else
{
uint8_t v_tag_1595_; 
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1571_);
lean_dec_ref(v___y_1570_);
lean_dec_ref(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1595_ = 1;
struct lean_results_1 _res = {v___y_1578_, v_tag_1595_};
return _res;
}
}
else
{
uint8_t v_tag_1596_; 
lean_dec_ref(v___y_1571_);
lean_dec_ref(v___y_1570_);
lean_dec_ref(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1596_ = 1;
struct lean_results_1 _res = {v___y_1576_, v_tag_1596_};
return _res;
}
}
v___jp_1597_:
{
lean_object* v___y_1612_; uint8_t v___y_1613_; 
lean_inc_ref(v___y_1601_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v___y_1599_, v___y_1601_, v___y_1604_, v___y_1605_, v___y_1609_, v___y_1608_, v___y_1611_);
v___y_1612_ = _res.v0;
v___y_1613_ = _res.v1;
}
if (v___y_1613_ == 0)
{
uint8_t v___x_1614_; 
v___x_1614_ = lean_unbox(v___y_1612_);
lean_dec(v___y_1612_);
if (v___x_1614_ == 0)
{
lean_object* v___x_1616_; 
lean_inc(v_mvarId_1457_);
if (v_isShared_1503_ == 0)
{
lean_ctor_set_tag(v___x_1502_, 1);
lean_ctor_set(v___x_1502_, 0, v_mvarId_1457_);
v___x_1616_ = v___x_1502_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v_mvarId_1457_);
v___x_1616_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___y_1631_; uint8_t v___y_1632_; 
v___x_1617_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__8, &l_Lean_MVarId_rewrite___lam__1___closed__8_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__8);
lean_inc_ref(v___y_1603_);
v___x_1618_ = l_Lean_MessageData_ofExpr(v___y_1603_);
v___x_1619_ = l_Lean_indentD(v___x_1618_);
v___x_1620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1617_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
v___x_1621_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__10, &l_Lean_MVarId_rewrite___lam__1___closed__10_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__10);
v___x_1622_ = l_Lean_indentExpr(v___y_1600_);
v___x_1623_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1621_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
v___x_1624_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__12, &l_Lean_MVarId_rewrite___lam__1___closed__12_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__12);
v___x_1625_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1623_);
lean_ctor_set(v___x_1625_, 1, v___x_1624_);
lean_inc_ref(v___y_1606_);
v___x_1626_ = l_Lean_indentExpr(v___y_1606_);
v___x_1627_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1625_);
lean_ctor_set(v___x_1627_, 1, v___x_1626_);
v___x_1628_ = l_Lean_MessageData_note(v___x_1627_);
v___x_1629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1620_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
v___x_1630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
lean_inc(v___x_1458_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1458_, v___x_1616_, v___x_1630_, v___y_1605_, v___y_1609_, v___y_1608_, v___y_1611_);
v___y_1631_ = _res.v0;
v___y_1632_ = _res.v1;
}
lean_dec_ref_known(v___x_1630_, 1);
if (v___y_1632_ == 0)
{
lean_dec(v___y_1631_);
v___y_1565_ = v___y_1598_;
v___y_1566_ = v___y_1602_;
v___y_1567_ = v___y_1603_;
v___y_1568_ = v___y_1607_;
v___y_1569_ = v___y_1606_;
v___y_1570_ = v___y_1610_;
v___y_1571_ = v___y_1601_;
v___y_1572_ = v___y_1605_;
v___y_1573_ = v___y_1609_;
v___y_1574_ = v___y_1608_;
v___y_1575_ = v___y_1611_;
goto v___jp_1564_;
}
else
{
uint8_t v_tag_1633_; 
lean_dec_ref(v___y_1610_);
lean_dec_ref(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec_ref(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec_ref(v___y_1598_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1633_ = 1;
struct lean_results_1 _res = {v___y_1631_, v_tag_1633_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1600_);
lean_del_object(v___x_1502_);
v___y_1565_ = v___y_1598_;
v___y_1566_ = v___y_1602_;
v___y_1567_ = v___y_1603_;
v___y_1568_ = v___y_1607_;
v___y_1569_ = v___y_1606_;
v___y_1570_ = v___y_1610_;
v___y_1571_ = v___y_1601_;
v___y_1572_ = v___y_1605_;
v___y_1573_ = v___y_1609_;
v___y_1574_ = v___y_1608_;
v___y_1575_ = v___y_1611_;
goto v___jp_1564_;
}
}
else
{
uint8_t v_tag_1635_; 
lean_dec_ref(v___y_1610_);
lean_dec_ref(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec_ref(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec_ref(v___y_1598_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1635_ = 1;
struct lean_results_1 _res = {v___y_1612_, v_tag_1635_};
return _res;
}
}
v___jp_1636_:
{
uint8_t v___x_1652_; 
v___x_1652_ = l_Lean_Exception_isInterrupt(v_a_1651_);
if (v___x_1652_ == 0)
{
uint8_t v___x_1653_; 
lean_inc_ref(v_a_1651_);
v___x_1653_ = l_Lean_Exception_isRuntime(v_a_1651_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___y_1681_; uint8_t v___y_1682_; 
lean_inc(v_mvarId_1457_);
v___x_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1654_, 0, v_mvarId_1457_);
v___x_1655_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__14, &l_Lean_MVarId_rewrite___lam__1___closed__14_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__14);
lean_inc_ref(v___y_1642_);
v___x_1656_ = l_Lean_MessageData_ofExpr(v___y_1642_);
v___x_1657_ = l_Lean_indentD(v___x_1656_);
v___x_1658_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1655_);
lean_ctor_set(v___x_1658_, 1, v___x_1657_);
v___x_1659_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__16, &l_Lean_MVarId_rewrite___lam__1___closed__16_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__16);
v___x_1660_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1658_);
lean_ctor_set(v___x_1660_, 1, v___x_1659_);
v___x_1661_ = l_Lean_Exception_toMessageData(v_a_1651_);
lean_dec_ref(v_a_1651_);
v___x_1662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1660_);
lean_ctor_set(v___x_1662_, 1, v___x_1661_);
v___x_1663_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__18, &l_Lean_MVarId_rewrite___lam__1___closed__18_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__18);
v___x_1664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1662_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
v___x_1665_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__6));
v___x_1666_ = l_Lean_MessageData_ofConstName(v___x_1665_, v___x_1653_);
v___x_1667_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1664_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__20, &l_Lean_MVarId_rewrite___lam__1___closed__20_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__20);
v___x_1669_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
v___x_1670_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__23));
v___x_1671_ = l_Lean_MessageData_ofConstName(v___x_1670_, v___x_1653_);
v___x_1672_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1669_);
lean_ctor_set(v___x_1672_, 1, v___x_1671_);
v___x_1673_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__25, &l_Lean_MVarId_rewrite___lam__1___closed__25_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__25);
v___x_1674_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1672_);
lean_ctor_set(v___x_1674_, 1, v___x_1673_);
v___x_1675_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__27));
v___x_1676_ = l_Lean_MessageData_ofConstName(v___x_1675_, v___x_1653_);
v___x_1677_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1674_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
v___x_1678_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__29, &l_Lean_MVarId_rewrite___lam__1___closed__29_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__29);
v___x_1679_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1677_);
lean_ctor_set(v___x_1679_, 1, v___x_1678_);
v___x_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1679_);
lean_inc(v___x_1458_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1458_, v___x_1654_, v___x_1680_, v___y_1643_, v___y_1648_, v___y_1647_, v___y_1650_);
v___y_1681_ = _res.v0;
v___y_1682_ = _res.v1;
}
lean_dec_ref_known(v___x_1680_, 1);
if (v___y_1682_ == 0)
{
lean_dec(v___y_1681_);
v___y_1598_ = v___y_1637_;
v___y_1599_ = v___y_1638_;
v___y_1600_ = v___y_1639_;
v___y_1601_ = v___y_1640_;
v___y_1602_ = v___y_1641_;
v___y_1603_ = v___y_1642_;
v___y_1604_ = v___y_1644_;
v___y_1605_ = v___y_1643_;
v___y_1606_ = v___y_1645_;
v___y_1607_ = v___y_1646_;
v___y_1608_ = v___y_1647_;
v___y_1609_ = v___y_1648_;
v___y_1610_ = v___y_1649_;
v___y_1611_ = v___y_1650_;
goto v___jp_1597_;
}
else
{
uint8_t v_tag_1683_; 
lean_dec_ref(v___y_1649_);
lean_dec_ref(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1683_ = 1;
struct lean_results_1 _res = {v___y_1681_, v_tag_1683_};
return _res;
}
}
else
{
uint8_t v_tag_1684_; 
lean_dec_ref(v___y_1649_);
lean_dec_ref(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1684_ = 1;
struct lean_results_1 _res = {v_a_1651_, v_tag_1684_};
return _res;
}
}
else
{
uint8_t v_tag_1685_; 
lean_dec_ref(v___y_1649_);
lean_dec_ref(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1685_ = 1;
struct lean_results_1 _res = {v_a_1651_, v_tag_1685_};
return _res;
}
}
v___jp_1686_:
{
lean_object* v___x_1699_; 
lean_inc_ref(v___y_1691_);
v___x_1699_ = lean_infer_type(v___y_1691_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_);
if (lean_ptr_tag(v___x_1699_) == 0)
{
lean_object* v_a_1700_; lean_object* v___f_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; lean_object* v___x_1704_; lean_object* v___y_1705_; uint8_t v___y_1706_; 
v_a_1700_ = lean_ctor_get(v___x_1699_, 0);
lean_inc_n(v_a_1700_, 2);
lean_dec_ref_known(v___x_1699_, 1);
v___f_1701_ = lean_alloc_closure((void*)(l_Lean_MVarId_rewrite___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1701_, 0, v___y_1687_);
lean_closure_set(v___f_1701_, 1, v_a_1700_);
v___x_1702_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1));
v___x_1703_ = 0;
lean_inc_ref(v___y_1693_);
lean_inc_ref_n(v___y_1692_, 2);
v___x_1704_ = l_Lean_mkLambda(v___x_1702_, v___x_1703_, v___y_1692_, v___y_1693_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(v___y_1692_, v___y_1693_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_);
v___y_1705_ = _res.v0;
v___y_1706_ = _res.v1;
}
if (v___y_1706_ == 0)
{
uint8_t v___x_1707_; 
v___x_1707_ = lean_unbox(v___y_1705_);
lean_dec(v___y_1705_);
if (v___x_1707_ == 0)
{
uint8_t v___x_1708_; lean_object* v___y_1709_; uint8_t v___y_1710_; 
v___x_1708_ = 0;
lean_inc_ref(v___x_1704_);
{
struct lean_results_1 _res = l_Lean_Meta_check(v___x_1704_, v___x_1708_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
lean_dec(v___y_1709_);
v___y_1598_ = v_a_1700_;
v___y_1599_ = v___x_1702_;
v___y_1600_ = v___y_1691_;
v___y_1601_ = v___y_1692_;
v___y_1602_ = v___y_1688_;
v___y_1603_ = v___x_1704_;
v___y_1604_ = v___f_1701_;
v___y_1605_ = v___y_1695_;
v___y_1606_ = v___y_1689_;
v___y_1607_ = v___y_1690_;
v___y_1608_ = v___y_1697_;
v___y_1609_ = v___y_1696_;
v___y_1610_ = v_eNew_1694_;
v___y_1611_ = v___y_1698_;
goto v___jp_1597_;
}
else
{
v___y_1637_ = v_a_1700_;
v___y_1638_ = v___x_1702_;
v___y_1639_ = v___y_1691_;
v___y_1640_ = v___y_1692_;
v___y_1641_ = v___y_1688_;
v___y_1642_ = v___x_1704_;
v___y_1643_ = v___y_1695_;
v___y_1644_ = v___f_1701_;
v___y_1645_ = v___y_1689_;
v___y_1646_ = v___y_1690_;
v___y_1647_ = v___y_1697_;
v___y_1648_ = v___y_1696_;
v___y_1649_ = v_eNew_1694_;
v___y_1650_ = v___y_1698_;
v_a_1651_ = v___y_1709_;
goto v___jp_1636_;
}
}
else
{
v___y_1598_ = v_a_1700_;
v___y_1599_ = v___x_1702_;
v___y_1600_ = v___y_1691_;
v___y_1601_ = v___y_1692_;
v___y_1602_ = v___y_1688_;
v___y_1603_ = v___x_1704_;
v___y_1604_ = v___f_1701_;
v___y_1605_ = v___y_1695_;
v___y_1606_ = v___y_1689_;
v___y_1607_ = v___y_1690_;
v___y_1608_ = v___y_1697_;
v___y_1609_ = v___y_1696_;
v___y_1610_ = v_eNew_1694_;
v___y_1611_ = v___y_1698_;
goto v___jp_1597_;
}
}
else
{
v___y_1637_ = v_a_1700_;
v___y_1638_ = v___x_1702_;
v___y_1639_ = v___y_1691_;
v___y_1640_ = v___y_1692_;
v___y_1641_ = v___y_1688_;
v___y_1642_ = v___x_1704_;
v___y_1643_ = v___y_1695_;
v___y_1644_ = v___f_1701_;
v___y_1645_ = v___y_1689_;
v___y_1646_ = v___y_1690_;
v___y_1647_ = v___y_1697_;
v___y_1648_ = v___y_1696_;
v___y_1649_ = v_eNew_1694_;
v___y_1650_ = v___y_1698_;
v_a_1651_ = v___y_1705_;
goto v___jp_1636_;
}
}
else
{
lean_object* v_a_1711_; uint8_t v_tag_1712_; 
lean_dec_ref(v_eNew_1694_);
lean_dec_ref(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec_ref(v___y_1689_);
lean_dec_ref(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_a_1711_ = lean_ctor_get(v___x_1699_, 0);
lean_inc(v_a_1711_);
lean_dec_ref_known(v___x_1699_, 1);
v_tag_1712_ = 1;
struct lean_results_1 _res = {v_a_1711_, v_tag_1712_};
return _res;
}
}
v___jp_1713_:
{
lean_object* v___x_1724_; lean_object* v___y_1725_; uint8_t v___y_1726_; uint8_t v___x_1727_; 
v___x_1724_ = lean_expr_instantiate1(v___y_1714_, v___y_1717_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v___x_1724_, v___y_1721_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
v___x_1727_ = l_Lean_Expr_hasBinderNameHint(v___y_1717_);
if (v___x_1727_ == 0)
{
lean_inc_ref(v___y_1714_);
v___y_1687_ = v___y_1714_;
v___y_1688_ = v___y_1715_;
v___y_1689_ = v___y_1716_;
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1718_;
v___y_1692_ = v___y_1719_;
v___y_1693_ = v___y_1714_;
v_eNew_1694_ = v___y_1725_;
v___y_1695_ = v___y_1720_;
v___y_1696_ = v___y_1721_;
v___y_1697_ = v___y_1722_;
v___y_1698_ = v___y_1723_;
goto v___jp_1686_;
}
else
{
lean_object* v___y_1728_; uint8_t v___y_1729_; 
{
struct lean_results_1 _res = l_Lean_Expr_resolveBinderNameHint(v___y_1725_, v___y_1722_, v___y_1723_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
lean_inc_ref(v___y_1714_);
v___y_1687_ = v___y_1714_;
v___y_1688_ = v___y_1715_;
v___y_1689_ = v___y_1716_;
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1718_;
v___y_1692_ = v___y_1719_;
v___y_1693_ = v___y_1714_;
v_eNew_1694_ = v___y_1728_;
v___y_1695_ = v___y_1720_;
v___y_1696_ = v___y_1721_;
v___y_1697_ = v___y_1722_;
v___y_1698_ = v___y_1723_;
goto v___jp_1686_;
}
else
{
uint8_t v_tag_1730_; 
lean_dec_ref(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1730_ = 1;
struct lean_results_1 _res = {v___y_1728_, v_tag_1730_};
return _res;
}
}
}
v___jp_1731_:
{
lean_object* v___y_1740_; uint8_t v___y_1741_; uint8_t v_transparency_1742_; uint8_t v_offsetCnstrs_1743_; lean_object* v_occs_1744_; lean_object* v___x_1745_; uint8_t v_foApprox_1746_; uint8_t v_ctxApprox_1747_; uint8_t v_quasiPatternApprox_1748_; uint8_t v_constApprox_1749_; uint8_t v_isDefEqStuckEx_1750_; uint8_t v_unificationHints_1751_; uint8_t v_proofIrrelevance_1752_; uint8_t v_assignSyntheticOpaque_1753_; uint8_t v_etaStruct_1754_; uint8_t v_univApprox_1755_; uint8_t v_iota_1756_; uint8_t v_beta_1757_; uint8_t v_proj_1758_; uint8_t v_zeta_1759_; uint8_t v_zetaDelta_1760_; uint8_t v_zetaUnused_1761_; uint8_t v_zetaHave_1762_; uint8_t v_canUnfoldPredicateConfig_1763_; uint8_t v_stringLitToCtor_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1811_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_e_1460_, v___y_1737_);
v___y_1740_ = _res.v0;
v___y_1741_ = _res.v1;
}
v_transparency_1742_ = lean_ctor_get_uint8(v_config_1461_, sizeof(void*)*1);
v_offsetCnstrs_1743_ = lean_ctor_get_uint8(v_config_1461_, sizeof(void*)*1 + 1);
v_occs_1744_ = lean_ctor_get(v_config_1461_, 0);
lean_inc(v_occs_1744_);
lean_dec_ref(v_config_1461_);
v___x_1745_ = l_Lean_Meta_Context_config(v___y_1736_);
v_foApprox_1746_ = lean_ctor_get_uint8(v___x_1745_, 0);
v_ctxApprox_1747_ = lean_ctor_get_uint8(v___x_1745_, 1);
v_quasiPatternApprox_1748_ = lean_ctor_get_uint8(v___x_1745_, 2);
v_constApprox_1749_ = lean_ctor_get_uint8(v___x_1745_, 3);
v_isDefEqStuckEx_1750_ = lean_ctor_get_uint8(v___x_1745_, 4);
v_unificationHints_1751_ = lean_ctor_get_uint8(v___x_1745_, 5);
v_proofIrrelevance_1752_ = lean_ctor_get_uint8(v___x_1745_, 6);
v_assignSyntheticOpaque_1753_ = lean_ctor_get_uint8(v___x_1745_, 7);
v_etaStruct_1754_ = lean_ctor_get_uint8(v___x_1745_, 10);
v_univApprox_1755_ = lean_ctor_get_uint8(v___x_1745_, 11);
v_iota_1756_ = lean_ctor_get_uint8(v___x_1745_, 12);
v_beta_1757_ = lean_ctor_get_uint8(v___x_1745_, 13);
v_proj_1758_ = lean_ctor_get_uint8(v___x_1745_, 14);
v_zeta_1759_ = lean_ctor_get_uint8(v___x_1745_, 15);
v_zetaDelta_1760_ = lean_ctor_get_uint8(v___x_1745_, 16);
v_zetaUnused_1761_ = lean_ctor_get_uint8(v___x_1745_, 17);
v_zetaHave_1762_ = lean_ctor_get_uint8(v___x_1745_, 18);
v_canUnfoldPredicateConfig_1763_ = lean_ctor_get_uint8(v___x_1745_, 19);
v_stringLitToCtor_1764_ = lean_ctor_get_uint8(v___x_1745_, 20);
v_isSharedCheck_1811_ = !lean_is_exclusive(v___x_1745_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1766_ = v___x_1745_;
v_isShared_1767_ = v_isSharedCheck_1811_;
goto v_resetjp_1765_;
}
else
{
lean_dec(v___x_1745_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1811_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
uint8_t v_trackZetaDelta_1768_; lean_object* v_zetaDeltaSet_1769_; lean_object* v_lctx_1770_; lean_object* v_localInstances_1771_; lean_object* v_defEqCtx_x3f_1772_; lean_object* v_synthPendingDepth_1773_; lean_object* v_customCanUnfoldPredicate_x3f_1774_; uint8_t v_univApprox_1775_; uint8_t v_inTypeClassResolution_1776_; uint8_t v_cacheInferType_1777_; lean_object* v___x_1779_; 
v_trackZetaDelta_1768_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7);
v_zetaDeltaSet_1769_ = lean_ctor_get(v___y_1736_, 1);
v_lctx_1770_ = lean_ctor_get(v___y_1736_, 2);
v_localInstances_1771_ = lean_ctor_get(v___y_1736_, 3);
v_defEqCtx_x3f_1772_ = lean_ctor_get(v___y_1736_, 4);
v_synthPendingDepth_1773_ = lean_ctor_get(v___y_1736_, 5);
v_customCanUnfoldPredicate_x3f_1774_ = lean_ctor_get(v___y_1736_, 6);
v_univApprox_1775_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1776_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7 + 2);
v_cacheInferType_1777_ = lean_ctor_get_uint8(v___y_1736_, sizeof(void*)*7 + 3);
if (v_isShared_1767_ == 0)
{
v___x_1779_ = v___x_1766_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 0, v_foApprox_1746_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 1, v_ctxApprox_1747_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 2, v_quasiPatternApprox_1748_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 3, v_constApprox_1749_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 4, v_isDefEqStuckEx_1750_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 5, v_unificationHints_1751_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 6, v_proofIrrelevance_1752_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 7, v_assignSyntheticOpaque_1753_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 10, v_etaStruct_1754_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 11, v_univApprox_1755_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 12, v_iota_1756_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 13, v_beta_1757_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 14, v_proj_1758_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 15, v_zeta_1759_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 16, v_zetaDelta_1760_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 17, v_zetaUnused_1761_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 18, v_zetaHave_1762_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 19, v_canUnfoldPredicateConfig_1763_);
lean_ctor_set_uint8(v_reuseFailAlloc_1810_, 20, v_stringLitToCtor_1764_);
v___x_1779_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
uint64_t v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___y_1783_; uint8_t v___y_1784_; 
lean_ctor_set_uint8(v___x_1779_, 8, v_offsetCnstrs_1743_);
lean_ctor_set_uint8(v___x_1779_, 9, v_transparency_1742_);
v___x_1780_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1779_);
v___x_1781_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1781_, 0, v___x_1779_);
lean_ctor_set_uint64(v___x_1781_, sizeof(void*)*1, v___x_1780_);
lean_inc(v_customCanUnfoldPredicate_x3f_1774_);
lean_inc(v_synthPendingDepth_1773_);
lean_inc(v_defEqCtx_x3f_1772_);
lean_inc_ref(v_localInstances_1771_);
lean_inc_ref(v_lctx_1770_);
lean_inc(v_zetaDeltaSet_1769_);
v___x_1782_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1782_, 0, v___x_1781_);
lean_ctor_set(v___x_1782_, 1, v_zetaDeltaSet_1769_);
lean_ctor_set(v___x_1782_, 2, v_lctx_1770_);
lean_ctor_set(v___x_1782_, 3, v_localInstances_1771_);
lean_ctor_set(v___x_1782_, 4, v_defEqCtx_x3f_1772_);
lean_ctor_set(v___x_1782_, 5, v_synthPendingDepth_1773_);
lean_ctor_set(v___x_1782_, 6, v_customCanUnfoldPredicate_x3f_1774_);
lean_ctor_set_uint8(v___x_1782_, sizeof(void*)*7, v_trackZetaDelta_1768_);
lean_ctor_set_uint8(v___x_1782_, sizeof(void*)*7 + 1, v_univApprox_1775_);
lean_ctor_set_uint8(v___x_1782_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1776_);
lean_ctor_set_uint8(v___x_1782_, sizeof(void*)*7 + 3, v_cacheInferType_1777_);
lean_inc_ref(v___y_1734_);
lean_inc(v___y_1740_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v___y_1740_, v___y_1734_, v_occs_1744_, v___x_1782_, v___y_1737_, v___y_1738_, v___y_1739_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
if (v___y_1784_ == 0)
{
uint8_t v___x_1785_; 
v___x_1785_ = l_Lean_Expr_hasLooseBVars(v___y_1783_);
if (v___x_1785_ == 0)
{
lean_object* v___y_1786_; uint8_t v___y_1787_; 
lean_inc_ref(v___y_1734_);
lean_inc(v___y_1740_);
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v___y_1740_, v___y_1734_, v___x_1782_, v___y_1737_, v___y_1738_, v___y_1739_);
v___y_1786_ = _res.v0;
v___y_1787_ = _res.v1;
}
lean_dec_ref_known(v___x_1782_, 7);
if (v___y_1787_ == 0)
{
lean_object* v_fst_1788_; lean_object* v_snd_1789_; lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1807_; 
v_fst_1788_ = lean_ctor_get(v___y_1786_, 0);
v_snd_1789_ = lean_ctor_get(v___y_1786_, 1);
v_isSharedCheck_1807_ = !lean_is_exclusive(v___y_1786_);
if (v_isSharedCheck_1807_ == 0)
{
v___x_1791_ = v___y_1786_;
v_isShared_1792_ = v_isSharedCheck_1807_;
goto v_resetjp_1790_;
}
else
{
lean_inc(v_snd_1789_);
lean_inc(v_fst_1788_);
lean_dec(v___y_1786_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1807_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1797_; 
lean_inc(v_mvarId_1457_);
v___x_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1793_, 0, v_mvarId_1457_);
v___x_1794_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__31, &l_Lean_MVarId_rewrite___lam__1___closed__31_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__31);
v___x_1795_ = l_Lean_indentExpr(v_snd_1789_);
if (v_isShared_1792_ == 0)
{
lean_ctor_set_tag(v___x_1791_, 8);
lean_ctor_set(v___x_1791_, 1, v___x_1795_);
lean_ctor_set(v___x_1791_, 0, v___x_1794_);
v___x_1797_ = v___x_1791_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v___x_1795_);
v___x_1797_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; 
v___x_1798_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__33, &l_Lean_MVarId_rewrite___lam__1___closed__33_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__33);
v___x_1799_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1797_);
lean_ctor_set(v___x_1799_, 1, v___x_1798_);
v___x_1800_ = l_Lean_indentExpr(v_fst_1788_);
v___x_1801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1799_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
lean_inc(v___x_1458_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1458_, v___x_1793_, v___x_1802_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
lean_dec_ref_known(v___x_1802_, 1);
if (v___y_1804_ == 0)
{
lean_dec(v___y_1803_);
v___y_1714_ = v___y_1783_;
v___y_1715_ = v___y_1732_;
v___y_1716_ = v___y_1734_;
v___y_1717_ = v___y_1733_;
v___y_1718_ = v___y_1740_;
v___y_1719_ = v___y_1735_;
v___y_1720_ = v___y_1736_;
v___y_1721_ = v___y_1737_;
v___y_1722_ = v___y_1738_;
v___y_1723_ = v___y_1739_;
goto v___jp_1713_;
}
else
{
uint8_t v_tag_1805_; 
lean_dec(v___y_1783_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v___y_1732_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v___y_1803_, v_tag_1805_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1808_; 
lean_dec(v___y_1783_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v___y_1732_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1808_ = 1;
struct lean_results_1 _res = {v___y_1786_, v_tag_1808_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1782_, 7);
v___y_1714_ = v___y_1783_;
v___y_1715_ = v___y_1732_;
v___y_1716_ = v___y_1734_;
v___y_1717_ = v___y_1733_;
v___y_1718_ = v___y_1740_;
v___y_1719_ = v___y_1735_;
v___y_1720_ = v___y_1736_;
v___y_1721_ = v___y_1737_;
v___y_1722_ = v___y_1738_;
v___y_1723_ = v___y_1739_;
goto v___jp_1713_;
}
}
else
{
uint8_t v_tag_1809_; 
lean_dec_ref_known(v___x_1782_, 7);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v___y_1732_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1809_ = 1;
struct lean_results_1 _res = {v___y_1783_, v_tag_1809_};
return _res;
}
}
}
}
v___jp_1812_:
{
lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = l_Lean_Expr_getAppFn(v_lhs_1816_);
v___x_1823_ = l_Lean_Expr_isMVar(v___x_1822_);
lean_dec_ref(v___x_1822_);
if (v___x_1823_ == 0)
{
lean_dec_ref(v_heqType_1815_);
v___y_1732_ = v_heq_1814_;
v___y_1733_ = v_rhs_1817_;
v___y_1734_ = v_lhs_1816_;
v___y_1735_ = v___y_1813_;
v___y_1736_ = v___y_1818_;
v___y_1737_ = v___y_1819_;
v___y_1738_ = v___y_1820_;
v___y_1739_ = v___y_1821_;
goto v___jp_1731_;
}
else
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___y_1831_; uint8_t v___y_1832_; uint8_t v_tag_1833_; 
lean_dec_ref(v_rhs_1817_);
lean_dec_ref(v_heq_1814_);
lean_dec_ref(v___y_1813_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v___x_1824_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__35, &l_Lean_MVarId_rewrite___lam__1___closed__35_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__35);
v___x_1825_ = l_Lean_MessageData_ofExpr(v_lhs_1816_);
v___x_1826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1824_);
lean_ctor_set(v___x_1826_, 1, v___x_1825_);
v___x_1827_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__37, &l_Lean_MVarId_rewrite___lam__1___closed__37_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__37);
v___x_1828_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1826_);
lean_ctor_set(v___x_1828_, 1, v___x_1827_);
v___x_1829_ = l_Lean_indentExpr(v_heqType_1815_);
v___x_1830_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1828_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v___x_1830_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1831_, v_tag_1833_};
return _res;
}
}
v___jp_1834_:
{
lean_object* v___y_1841_; uint8_t v___y_1842_; 
lean_inc_ref(v_heqType_1836_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_heqType_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
if (!lean_is_scalar(v___y_1841_))
{
lean_object* v_val_1849_; lean_object* v_snd_1850_; 
v_val_1849_ = lean_ctor_get(v___y_1841_, 0);
lean_inc(v_val_1849_);
lean_dec_ref_known(v___y_1841_, 1);
v_snd_1850_ = lean_ctor_get(v_val_1849_, 1);
lean_inc(v_snd_1850_);
if (v_symm_1462_ == 0)
{
lean_object* v_fst_1851_; lean_object* v_fst_1852_; lean_object* v_snd_1853_; 
v_fst_1851_ = lean_ctor_get(v_val_1849_, 0);
lean_inc(v_fst_1851_);
lean_dec(v_val_1849_);
v_fst_1852_ = lean_ctor_get(v_snd_1850_, 0);
lean_inc(v_fst_1852_);
v_snd_1853_ = lean_ctor_get(v_snd_1850_, 1);
lean_inc(v_snd_1853_);
lean_dec(v_snd_1850_);
v___y_1813_ = v_fst_1851_;
v_heq_1814_ = v_heq_1835_;
v_heqType_1815_ = v_heqType_1836_;
v_lhs_1816_ = v_fst_1852_;
v_rhs_1817_ = v_snd_1853_;
v___y_1818_ = v___y_1837_;
v___y_1819_ = v___y_1838_;
v___y_1820_ = v___y_1839_;
v___y_1821_ = v___y_1840_;
goto v___jp_1812_;
}
else
{
lean_object* v_fst_1854_; lean_object* v_fst_1855_; lean_object* v_snd_1856_; lean_object* v___y_1857_; uint8_t v___y_1858_; 
lean_dec_ref(v_heqType_1836_);
v_fst_1854_ = lean_ctor_get(v_val_1849_, 0);
lean_inc(v_fst_1854_);
lean_dec(v_val_1849_);
v_fst_1855_ = lean_ctor_get(v_snd_1850_, 0);
lean_inc(v_fst_1855_);
v_snd_1856_ = lean_ctor_get(v_snd_1850_, 1);
lean_inc(v_snd_1856_);
lean_dec(v_snd_1850_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v_heq_1835_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1857_ = _res.v0;
v___y_1858_ = _res.v1;
}
if (v___y_1858_ == 0)
{
lean_object* v___y_1859_; uint8_t v___y_1860_; 
lean_inc(v_fst_1855_);
lean_inc(v_snd_1856_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_snd_1856_, v_fst_1855_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1859_ = _res.v0;
v___y_1860_ = _res.v1;
}
if (v___y_1860_ == 0)
{
v___y_1813_ = v_fst_1854_;
v_heq_1814_ = v___y_1857_;
v_heqType_1815_ = v___y_1859_;
v_lhs_1816_ = v_snd_1856_;
v_rhs_1817_ = v_fst_1855_;
v___y_1818_ = v___y_1837_;
v___y_1819_ = v___y_1838_;
v___y_1820_ = v___y_1839_;
v___y_1821_ = v___y_1840_;
goto v___jp_1812_;
}
else
{
uint8_t v_tag_1861_; 
lean_dec(v___y_1857_);
lean_dec(v_snd_1856_);
lean_dec(v_fst_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1859_, v_tag_1861_};
return _res;
}
}
else
{
uint8_t v_tag_1862_; 
lean_dec(v_snd_1856_);
lean_dec(v_fst_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1862_ = 1;
struct lean_results_1 _res = {v___y_1857_, v_tag_1862_};
return _res;
}
}
}
else
{
lean_object* v___y_1843_; uint8_t v___y_1844_; 
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
lean_inc_ref(v_heqType_1836_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_heqType_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1843_ = _res.v0;
v___y_1844_ = _res.v1;
}
if (v___y_1844_ == 0)
{
uint8_t v___x_1845_; 
v___x_1845_ = lean_unbox(v___y_1843_);
lean_dec(v___y_1843_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; 
v___x_1846_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__38));
v___y_1469_ = v___y_1840_;
v___y_1470_ = v___y_1839_;
v___y_1471_ = v___y_1837_;
v___y_1472_ = v___y_1838_;
v___y_1473_ = v_heqType_1836_;
v___y_1474_ = v_heq_1835_;
v___y_1475_ = v___x_1846_;
goto v___jp_1468_;
}
else
{
lean_object* v___x_1847_; 
v___x_1847_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__39));
v___y_1469_ = v___y_1840_;
v___y_1470_ = v___y_1839_;
v___y_1471_ = v___y_1837_;
v___y_1472_ = v___y_1838_;
v___y_1473_ = v_heqType_1836_;
v___y_1474_ = v_heq_1835_;
v___y_1475_ = v___x_1847_;
goto v___jp_1468_;
}
}
else
{
uint8_t v_tag_1848_; 
lean_dec_ref(v_heqType_1836_);
lean_dec_ref(v_heq_1835_);
v_tag_1848_ = 1;
struct lean_results_1 _res = {v___y_1843_, v_tag_1848_};
return _res;
}
}
}
else
{
uint8_t v_tag_1863_; 
lean_dec_ref(v_heqType_1836_);
lean_dec_ref(v_heq_1835_);
lean_del_object(v___x_1518_);
lean_dec(v_fst_1515_);
lean_del_object(v___x_1513_);
lean_dec(v_fst_1511_);
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1863_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1863_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1878_; 
lean_del_object(v___x_1502_);
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1878_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1878_};
return _res;
}
}
}
else
{
lean_object* v_a_1880_; uint8_t v_tag_1881_; 
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_a_1880_ = lean_ctor_get(v___x_1499_, 0);
lean_inc(v_a_1880_);
lean_dec_ref_known(v___x_1499_, 1);
v_tag_1881_ = 1;
struct lean_results_1 _res = {v_a_1880_, v_tag_1881_};
return _res;
}
}
else
{
uint8_t v_tag_1882_; 
lean_dec_ref(v_config_1461_);
lean_dec_ref(v_e_1460_);
lean_dec_ref(v_heq_1459_);
lean_dec(v___x_1458_);
lean_dec(v_mvarId_1457_);
v_tag_1882_ = 1;
struct lean_results_1 _res = {v___y_1497_, v_tag_1882_};
return _res;
}
v___jp_1468_:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1476_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__1, &l_Lean_MVarId_rewrite___lam__1___closed__1_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__1);
v___x_1477_ = lean_unsigned_to_nat(30u);
v___x_1478_ = l_Lean_inlineExpr(v___y_1474_, v___x_1477_);
v___x_1479_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1476_);
lean_ctor_set(v___x_1479_, 1, v___x_1478_);
v___x_1480_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__3, &l_Lean_MVarId_rewrite___lam__1___closed__3_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__3);
v___x_1481_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1479_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
lean_inc_ref(v___y_1475_);
v___x_1482_ = l_Lean_stringToMessageData(v___y_1475_);
v___x_1483_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1481_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = l_Lean_indentExpr(v___y_1473_);
v___x_1485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
return l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v___x_1485_, v___y_1471_, v___y_1472_, v___y_1470_, v___y_1469_);
}
v___jp_1488_:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; uint8_t v_tag_1496_; 
v___x_1493_ = l_Array_append___redArg(v___y_1489_, v___y_1492_);
lean_dec_ref(v___y_1492_);
v___x_1494_ = lean_array_to_list(v___x_1493_);
v___x_1495_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1495_, 0, v___y_1491_);
lean_ctor_set(v___x_1495_, 1, v___y_1490_);
lean_ctor_set(v___x_1495_, 2, v___x_1494_);
v_tag_1496_ = 0;
struct lean_results_1 _res = {v___x_1495_, v_tag_1496_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__1___boxed(lean_object* v_mvarId_1883_, lean_object* v___x_1884_, lean_object* v_heq_1885_, lean_object* v_e_1886_, lean_object* v_config_1887_, lean_object* v_symm_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_){
_start:
{
uint8_t v_symm_boxed_1894_; lean_object* v_res_1895_; 
v_symm_boxed_1894_ = lean_unbox(v_symm_1888_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite___lam__1(v_mvarId_1883_, v___x_1884_, v_heq_1885_, v_e_1886_, v_config_1887_, v_symm_boxed_1894_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_);
v_res_1895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1895_, 0, _res.v0);
}
lean_dec(v___y_1892_);
lean_dec_ref(v___y_1891_);
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
return v_res_1895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rewrite(lean_object* v_mvarId_1899_, lean_object* v_e_1900_, lean_object* v_heq_1901_, uint8_t v_symm_1902_, lean_object* v_config_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_){
_start:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___f_1911_; 
v___x_1909_ = ((lean_object*)(l_Lean_MVarId_rewrite___closed__1));
v___x_1910_ = lean_box(v_symm_1902_);
lean_inc(v_mvarId_1899_);
v___f_1911_ = lean_alloc_closure((void*)(l_Lean_MVarId_rewrite___lam__1___boxed), 11, 6);
lean_closure_set(v___f_1911_, 0, v_mvarId_1899_);
lean_closure_set(v___f_1911_, 1, v___x_1909_);
lean_closure_set(v___f_1911_, 2, v_heq_1901_);
lean_closure_set(v___f_1911_, 3, v_e_1900_);
lean_closure_set(v___f_1911_, 4, v_config_1903_);
lean_closure_set(v___f_1911_, 5, v___x_1910_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(v_mvarId_1899_, v___f_1911_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___boxed(lean_object* v_mvarId_1914_, lean_object* v_e_1915_, lean_object* v_heq_1916_, lean_object* v_symm_1917_, lean_object* v_config_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_){
_start:
{
uint8_t v_symm_boxed_1924_; lean_object* v_res_1925_; 
v_symm_boxed_1924_ = lean_unbox(v_symm_1917_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite(v_mvarId_1914_, v_e_1915_, v_heq_1916_, v_symm_boxed_1924_, v_config_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec(v_a_1922_);
lean_dec_ref(v_a_1921_);
lean_dec(v_a_1920_);
lean_dec_ref(v_a_1919_);
return v_res_1925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0(lean_object* v_mvarId_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(v_mvarId_1926_, v___y_1928_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___boxed(lean_object* v_mvarId_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_){
_start:
{
lean_object* v_res_1940_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0(v_mvarId_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_);
v_res_1940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1940_, 0, _res.v0);
}
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec(v_mvarId_1934_);
return v_res_1940_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2(lean_object* v_00_u03b1_1941_, lean_object* v_msg_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_){
_start:
{
return l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v_msg_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___boxed(lean_object* v_00_u03b1_1950_, lean_object* v_msg_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v_res_1957_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2(v_00_u03b1_1950_, v_msg_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v_res_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1957_, 0, _res.v0);
}
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
return v_res_1957_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0(lean_object* v_00_u03b2_1958_, lean_object* v_x_1959_, lean_object* v_x_1960_){
_start:
{
uint8_t v___x_1961_; 
v___x_1961_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(v_x_1959_, v_x_1960_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1962_, lean_object* v_x_1963_, lean_object* v_x_1964_){
_start:
{
uint8_t v_res_1965_; lean_object* v_r_1966_; 
v_res_1965_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0(v_00_u03b2_1962_, v_x_1963_, v_x_1964_);
lean_dec(v_x_1964_);
lean_dec_ref(v_x_1963_);
v_r_1966_ = lean_box(v_res_1965_);
return v_r_1966_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4(lean_object* v_00_u03b2_1967_, lean_object* v_x_1968_, size_t v_x_1969_, lean_object* v_x_1970_){
_start:
{
uint8_t v___x_1971_; 
v___x_1971_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(v_x_1968_, v_x_1969_, v_x_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b2_1972_, lean_object* v_x_1973_, lean_object* v_x_1974_, lean_object* v_x_1975_){
_start:
{
size_t v_x_18004__boxed_1976_; uint8_t v_res_1977_; lean_object* v_r_1978_; 
v_x_18004__boxed_1976_ = lean_unbox_usize(v_x_1974_);
lean_dec(v_x_1974_);
v_res_1977_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4(v_00_u03b2_1972_, v_x_1973_, v_x_18004__boxed_1976_, v_x_1975_);
lean_dec(v_x_1975_);
lean_dec_ref(v_x_1973_);
v_r_1978_ = lean_box(v_res_1977_);
return v_r_1978_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10(lean_object* v_00_u03b2_1979_, lean_object* v_keys_1980_, lean_object* v_vals_1981_, lean_object* v_heq_1982_, lean_object* v_k_1983_, uint8_t v_miss_1984_, size_t v_i_1985_){
_start:
{
uint8_t v___x_1986_; 
v___x_1986_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(v_keys_1980_, v_k_1983_, v_miss_1984_, v_i_1985_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___boxed(lean_object* v_00_u03b2_1987_, lean_object* v_keys_1988_, lean_object* v_vals_1989_, lean_object* v_heq_1990_, lean_object* v_k_1991_, lean_object* v_miss_1992_, lean_object* v_i_1993_){
_start:
{
uint8_t v_miss_boxed_1994_; size_t v_i_boxed_1995_; uint8_t v_res_1996_; lean_object* v_r_1997_; 
v_miss_boxed_1994_ = lean_unbox(v_miss_1992_);
v_i_boxed_1995_ = lean_unbox_usize(v_i_1993_);
lean_dec(v_i_1993_);
v_res_1996_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10(v_00_u03b2_1987_, v_keys_1988_, v_vals_1989_, v_heq_1990_, v_k_1991_, v_miss_boxed_1994_, v_i_boxed_1995_);
lean_dec(v_k_1991_);
lean_dec_ref(v_vals_1989_);
lean_dec_ref(v_keys_1988_);
v_r_1997_ = lean_box(v_res_1996_);
return v_r_1997_;
}
}
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_MatchUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_KAbstract(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_BinderNameHint(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_BinderNameHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_MatchUtil(uint8_t builtin);
lean_object* initialize_Lean_Meta_KAbstract(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* initialize_Lean_Meta_BinderNameHint(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_BinderNameHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Rewrite(builtin);
}
#ifdef __cplusplus
}
#endif
