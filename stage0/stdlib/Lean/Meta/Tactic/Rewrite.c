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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_checkProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_appendParentTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getMVarsNoDelayed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_postprocessAppMVars(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_tactic_skipAssignedInstances;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasBinderNameHint(lean_object*);
lean_object* l_Lean_Expr_resolveBinderNameHint(lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
lean_object* l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "unexpected loose bound variable"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "type expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_a"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 106, 112, 29, 6, 211, 214, 169)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_MVarId_rewrite_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_rewrite___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rewrite"};
static const lean_object* l_Lean_MVarId_rewrite___closed__0 = (const lean_object*)&l_Lean_MVarId_rewrite___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_rewrite___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rewrite___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 67, 55, 19, 78, 216, 184, 166)}};
static const lean_object* l_Lean_MVarId_rewrite___closed__1 = (const lean_object*)&l_Lean_MVarId_rewrite___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_2_) == 0)
{
lean_object* v___x_3_; 
v___x_3_ = lean_box(0);
return v___x_3_;
}
else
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0(lean_object* v_k_34_, lean_object* v___y_35_, lean_object* v_b_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v___x_42_; 
lean_inc(v___y_40_);
lean_inc_ref(v___y_39_);
lean_inc(v___y_38_);
lean_inc_ref(v___y_37_);
lean_inc(v___y_35_);
v___x_42_ = lean_apply_7(v_k_34_, v_b_36_, v___y_35_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, lean_box(0));
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed(lean_object* v_k_43_, lean_object* v___y_44_, lean_object* v_b_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0(v_k_43_, v___y_44_, v_b_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_);
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_44_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(lean_object* v_name_52_, uint8_t v_bi_53_, lean_object* v_type_54_, lean_object* v_k_55_, uint8_t v_kind_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v___f_63_; lean_object* v___x_64_; 
lean_inc(v___y_57_);
v___f_63_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_63_, 0, v_k_55_);
lean_closure_set(v___f_63_, 1, v___y_57_);
v___x_64_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_52_, v_bi_53_, v_type_54_, v___f_63_, v_kind_56_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
if (lean_obj_tag(v___x_64_) == 0)
{
return v___x_64_;
}
else
{
lean_object* v_a_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_72_; 
v_a_65_ = lean_ctor_get(v___x_64_, 0);
v_isSharedCheck_72_ = !lean_is_exclusive(v___x_64_);
if (v_isSharedCheck_72_ == 0)
{
v___x_67_ = v___x_64_;
v_isShared_68_ = v_isSharedCheck_72_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_a_65_);
lean_dec(v___x_64_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_72_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v___x_70_; 
if (v_isShared_68_ == 0)
{
v___x_70_ = v___x_67_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v_a_65_);
v___x_70_ = v_reuseFailAlloc_71_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
return v___x_70_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___boxed(lean_object* v_name_73_, lean_object* v_bi_74_, lean_object* v_type_75_, lean_object* v_k_76_, lean_object* v_kind_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
uint8_t v_bi_boxed_84_; uint8_t v_kind_boxed_85_; lean_object* v_res_86_; 
v_bi_boxed_84_ = lean_unbox(v_bi_74_);
v_kind_boxed_85_ = lean_unbox(v_kind_77_);
v_res_86_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(v_name_73_, v_bi_boxed_84_, v_type_75_, v_k_76_, v_kind_boxed_85_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_);
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
lean_dec(v___y_78_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(lean_object* v_name_87_, lean_object* v_type_88_, lean_object* v_val_89_, lean_object* v_k_90_, uint8_t v_nondep_91_, uint8_t v_kind_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
lean_object* v___f_99_; lean_object* v___x_100_; 
lean_inc(v___y_93_);
v___f_99_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_99_, 0, v_k_90_);
lean_closure_set(v___f_99_, 1, v___y_93_);
v___x_100_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_87_, v_type_88_, v_val_89_, v___f_99_, v_nondep_91_, v_kind_92_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
if (lean_obj_tag(v___x_100_) == 0)
{
return v___x_100_;
}
else
{
lean_object* v_a_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_108_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_108_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_108_ == 0)
{
v___x_103_ = v___x_100_;
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_a_101_);
lean_dec(v___x_100_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
if (v_isShared_104_ == 0)
{
v___x_106_ = v___x_103_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_a_101_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg___boxed(lean_object* v_name_109_, lean_object* v_type_110_, lean_object* v_val_111_, lean_object* v_k_112_, lean_object* v_nondep_113_, lean_object* v_kind_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
uint8_t v_nondep_boxed_121_; uint8_t v_kind_boxed_122_; lean_object* v_res_123_; 
v_nondep_boxed_121_ = lean_unbox(v_nondep_113_);
v_kind_boxed_122_ = lean_unbox(v_kind_114_);
v_res_123_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(v_name_109_, v_type_110_, v_val_111_, v_k_112_, v_nondep_boxed_121_, v_kind_boxed_122_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v___y_115_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(lean_object* v_msgData_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v_env_131_; uint8_t v___x_132_; lean_object* v_env_133_; lean_object* v___x_134_; lean_object* v_toCold_135_; lean_object* v_mctx_136_; lean_object* v_lctx_137_; lean_object* v_options_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_130_ = lean_st_ref_get(v___y_128_);
v_env_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc_ref(v_env_131_);
lean_dec(v___x_130_);
v___x_132_ = 0;
v_env_133_ = l_Lean_Environment_setRecordingDeps(v_env_131_, v___x_132_);
v___x_134_ = lean_st_ref_get(v___y_126_);
v_toCold_135_ = lean_ctor_get(v___y_127_, 0);
v_mctx_136_ = lean_ctor_get(v___x_134_, 0);
lean_inc_ref(v_mctx_136_);
lean_dec(v___x_134_);
v_lctx_137_ = lean_ctor_get(v___y_125_, 2);
v_options_138_ = lean_ctor_get(v_toCold_135_, 2);
lean_inc_ref(v_options_138_);
lean_inc_ref(v_lctx_137_);
v___x_139_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_139_, 0, v_env_133_);
lean_ctor_set(v___x_139_, 1, v_mctx_136_);
lean_ctor_set(v___x_139_, 2, v_lctx_137_);
lean_ctor_set(v___x_139_, 3, v_options_138_);
v___x_140_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v_msgData_124_);
v___x_141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4___boxed(lean_object* v_msgData_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(v_msgData_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
lean_dec(v___y_146_);
lean_dec_ref(v___y_145_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(lean_object* v_msg_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_){
_start:
{
lean_object* v_ref_155_; lean_object* v___x_156_; lean_object* v_a_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_165_; 
v_ref_155_ = lean_ctor_get(v___y_152_, 2);
v___x_156_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(v_msg_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_a_157_ = lean_ctor_get(v___x_156_, 0);
v_isSharedCheck_165_ = !lean_is_exclusive(v___x_156_);
if (v_isSharedCheck_165_ == 0)
{
v___x_159_ = v___x_156_;
v_isShared_160_ = v_isSharedCheck_165_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_a_157_);
lean_dec(v___x_156_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_165_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v___x_161_; lean_object* v___x_163_; 
lean_inc(v_ref_155_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_ref_155_);
lean_ctor_set(v___x_161_, 1, v_a_157_);
if (v_isShared_160_ == 0)
{
lean_ctor_set_tag(v___x_159_, 1);
lean_ctor_set(v___x_159_, 0, v___x_161_);
v___x_163_ = v___x_159_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg___boxed(lean_object* v_msg_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v_msg_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(lean_object* v_a_173_, lean_object* v_b_174_, lean_object* v_x_175_){
_start:
{
if (lean_obj_tag(v_x_175_) == 0)
{
lean_dec(v_b_174_);
lean_dec_ref(v_a_173_);
return v_x_175_;
}
else
{
lean_object* v_key_176_; lean_object* v_value_177_; lean_object* v_tail_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_190_; 
v_key_176_ = lean_ctor_get(v_x_175_, 0);
v_value_177_ = lean_ctor_get(v_x_175_, 1);
v_tail_178_ = lean_ctor_get(v_x_175_, 2);
v_isSharedCheck_190_ = !lean_is_exclusive(v_x_175_);
if (v_isSharedCheck_190_ == 0)
{
v___x_180_ = v_x_175_;
v_isShared_181_ = v_isSharedCheck_190_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_tail_178_);
lean_inc(v_value_177_);
lean_inc(v_key_176_);
lean_dec(v_x_175_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_190_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
uint8_t v___x_182_; 
v___x_182_ = l_Lean_ExprStructEq_beq(v_key_176_, v_a_173_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(v_a_173_, v_b_174_, v_tail_178_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 2, v___x_183_);
v___x_185_ = v___x_180_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_key_176_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_value_177_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v___x_183_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
else
{
lean_object* v___x_188_; 
lean_dec(v_value_177_);
lean_dec(v_key_176_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 1, v_b_174_);
lean_ctor_set(v___x_180_, 0, v_a_173_);
v___x_188_ = v___x_180_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_a_173_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_b_174_);
lean_ctor_set(v_reuseFailAlloc_189_, 2, v_tail_178_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(lean_object* v_x_191_, lean_object* v_x_192_){
_start:
{
if (lean_obj_tag(v_x_192_) == 0)
{
return v_x_191_;
}
else
{
lean_object* v_key_193_; lean_object* v_value_194_; lean_object* v_tail_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_218_; 
v_key_193_ = lean_ctor_get(v_x_192_, 0);
v_value_194_ = lean_ctor_get(v_x_192_, 1);
v_tail_195_ = lean_ctor_get(v_x_192_, 2);
v_isSharedCheck_218_ = !lean_is_exclusive(v_x_192_);
if (v_isSharedCheck_218_ == 0)
{
v___x_197_ = v_x_192_;
v_isShared_198_ = v_isSharedCheck_218_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_tail_195_);
lean_inc(v_value_194_);
lean_inc(v_key_193_);
lean_dec(v_x_192_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_218_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_199_; uint64_t v___x_200_; uint64_t v___x_201_; uint64_t v___x_202_; uint64_t v_fold_203_; uint64_t v___x_204_; uint64_t v___x_205_; uint64_t v___x_206_; size_t v___x_207_; size_t v___x_208_; size_t v___x_209_; size_t v___x_210_; size_t v___x_211_; lean_object* v___x_212_; lean_object* v___x_214_; 
v___x_199_ = lean_array_get_size(v_x_191_);
v___x_200_ = l_Lean_ExprStructEq_hash(v_key_193_);
v___x_201_ = 32ULL;
v___x_202_ = lean_uint64_shift_right(v___x_200_, v___x_201_);
v_fold_203_ = lean_uint64_xor(v___x_200_, v___x_202_);
v___x_204_ = 16ULL;
v___x_205_ = lean_uint64_shift_right(v_fold_203_, v___x_204_);
v___x_206_ = lean_uint64_xor(v_fold_203_, v___x_205_);
v___x_207_ = lean_uint64_to_usize(v___x_206_);
v___x_208_ = lean_usize_of_nat(v___x_199_);
v___x_209_ = ((size_t)1ULL);
v___x_210_ = lean_usize_sub(v___x_208_, v___x_209_);
v___x_211_ = lean_usize_land(v___x_207_, v___x_210_);
v___x_212_ = lean_array_uget_borrowed(v_x_191_, v___x_211_);
lean_inc(v___x_212_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 2, v___x_212_);
v___x_214_ = v___x_197_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v_key_193_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_value_194_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v___x_212_);
v___x_214_ = v_reuseFailAlloc_217_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_215_; 
v___x_215_ = lean_array_uset(v_x_191_, v___x_211_, v___x_214_);
v_x_191_ = v___x_215_;
v_x_192_ = v_tail_195_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(lean_object* v_i_219_, lean_object* v_source_220_, lean_object* v_target_221_){
_start:
{
lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_222_ = lean_array_get_size(v_source_220_);
v___x_223_ = lean_nat_dec_lt(v_i_219_, v___x_222_);
if (v___x_223_ == 0)
{
lean_dec_ref(v_source_220_);
lean_dec(v_i_219_);
return v_target_221_;
}
else
{
lean_object* v_es_224_; lean_object* v___x_225_; lean_object* v_source_226_; lean_object* v_target_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v_es_224_ = lean_array_fget(v_source_220_, v_i_219_);
v___x_225_ = lean_box(0);
v_source_226_ = lean_array_fset(v_source_220_, v_i_219_, v___x_225_);
v_target_227_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(v_target_221_, v_es_224_);
v___x_228_ = lean_unsigned_to_nat(1u);
v___x_229_ = lean_nat_add(v_i_219_, v___x_228_);
lean_dec(v_i_219_);
v_i_219_ = v___x_229_;
v_source_220_ = v_source_226_;
v_target_221_ = v_target_227_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(lean_object* v_data_231_){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v_nbuckets_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_232_ = lean_array_get_size(v_data_231_);
v___x_233_ = lean_unsigned_to_nat(2u);
v_nbuckets_234_ = lean_nat_mul(v___x_232_, v___x_233_);
v___x_235_ = lean_unsigned_to_nat(0u);
v___x_236_ = lean_box(0);
v___x_237_ = lean_mk_array(v_nbuckets_234_, v___x_236_);
v___x_238_ = lean_array_propagate_mark(v_data_231_, v___x_237_);
v___x_239_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(v___x_235_, v_data_231_, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(lean_object* v_a_240_, lean_object* v_x_241_){
_start:
{
if (lean_obj_tag(v_x_241_) == 0)
{
uint8_t v___x_242_; 
v___x_242_ = 0;
return v___x_242_;
}
else
{
lean_object* v_key_243_; lean_object* v_tail_244_; uint8_t v___x_245_; 
v_key_243_ = lean_ctor_get(v_x_241_, 0);
v_tail_244_ = lean_ctor_get(v_x_241_, 2);
v___x_245_ = l_Lean_ExprStructEq_beq(v_key_243_, v_a_240_);
if (v___x_245_ == 0)
{
v_x_241_ = v_tail_244_;
goto _start;
}
else
{
return v___x_245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_247_, lean_object* v_x_248_){
_start:
{
uint8_t v_res_249_; lean_object* v_r_250_; 
v_res_249_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(v_a_247_, v_x_248_);
lean_dec(v_x_248_);
lean_dec_ref(v_a_247_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(lean_object* v_m_251_, lean_object* v_a_252_, lean_object* v_b_253_){
_start:
{
lean_object* v_size_254_; lean_object* v_buckets_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_298_; 
v_size_254_ = lean_ctor_get(v_m_251_, 0);
v_buckets_255_ = lean_ctor_get(v_m_251_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v_m_251_);
if (v_isSharedCheck_298_ == 0)
{
v___x_257_ = v_m_251_;
v_isShared_258_ = v_isSharedCheck_298_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_buckets_255_);
lean_inc(v_size_254_);
lean_dec(v_m_251_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_298_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint64_t v___x_262_; uint64_t v_fold_263_; uint64_t v___x_264_; uint64_t v___x_265_; uint64_t v___x_266_; size_t v___x_267_; size_t v___x_268_; size_t v___x_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v_bkt_272_; uint8_t v___x_273_; 
v___x_259_ = lean_array_get_size(v_buckets_255_);
v___x_260_ = l_Lean_ExprStructEq_hash(v_a_252_);
v___x_261_ = 32ULL;
v___x_262_ = lean_uint64_shift_right(v___x_260_, v___x_261_);
v_fold_263_ = lean_uint64_xor(v___x_260_, v___x_262_);
v___x_264_ = 16ULL;
v___x_265_ = lean_uint64_shift_right(v_fold_263_, v___x_264_);
v___x_266_ = lean_uint64_xor(v_fold_263_, v___x_265_);
v___x_267_ = lean_uint64_to_usize(v___x_266_);
v___x_268_ = lean_usize_of_nat(v___x_259_);
v___x_269_ = ((size_t)1ULL);
v___x_270_ = lean_usize_sub(v___x_268_, v___x_269_);
v___x_271_ = lean_usize_land(v___x_267_, v___x_270_);
v_bkt_272_ = lean_array_uget_borrowed(v_buckets_255_, v___x_271_);
v___x_273_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(v_a_252_, v_bkt_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; lean_object* v_size_x27_275_; lean_object* v___x_276_; lean_object* v_buckets_x27_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_274_ = lean_unsigned_to_nat(1u);
v_size_x27_275_ = lean_nat_add(v_size_254_, v___x_274_);
lean_dec(v_size_254_);
lean_inc(v_bkt_272_);
v___x_276_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_276_, 0, v_a_252_);
lean_ctor_set(v___x_276_, 1, v_b_253_);
lean_ctor_set(v___x_276_, 2, v_bkt_272_);
v_buckets_x27_277_ = lean_array_uset(v_buckets_255_, v___x_271_, v___x_276_);
v___x_278_ = lean_unsigned_to_nat(4u);
v___x_279_ = lean_nat_mul(v_size_x27_275_, v___x_278_);
v___x_280_ = lean_unsigned_to_nat(3u);
v___x_281_ = lean_nat_div(v___x_279_, v___x_280_);
lean_dec(v___x_279_);
v___x_282_ = lean_array_get_size(v_buckets_x27_277_);
v___x_283_ = lean_nat_dec_le(v___x_281_, v___x_282_);
lean_dec(v___x_281_);
if (v___x_283_ == 0)
{
lean_object* v_val_284_; lean_object* v___x_286_; 
v_val_284_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(v_buckets_x27_277_);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 1, v_val_284_);
lean_ctor_set(v___x_257_, 0, v_size_x27_275_);
v___x_286_ = v___x_257_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_size_x27_275_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_val_284_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
else
{
lean_object* v___x_289_; 
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 1, v_buckets_x27_277_);
lean_ctor_set(v___x_257_, 0, v_size_x27_275_);
v___x_289_ = v___x_257_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_size_x27_275_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v_buckets_x27_277_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
else
{
lean_object* v___x_291_; lean_object* v_buckets_x27_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
lean_inc(v_bkt_272_);
v___x_291_ = lean_box(0);
v_buckets_x27_292_ = lean_array_uset(v_buckets_255_, v___x_271_, v___x_291_);
v___x_293_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(v_a_252_, v_b_253_, v_bkt_272_);
v___x_294_ = lean_array_uset(v_buckets_x27_292_, v___x_271_, v___x_293_);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 1, v___x_294_);
v___x_296_ = v___x_257_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_size_254_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(lean_object* v_fst_299_, lean_object* v_a_300_, lean_object* v_____r_301_, lean_object* v_fType_x3f_302_, lean_object* v_j_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_310_ = lean_array_push(v_fst_299_, v_a_300_);
v___x_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_311_, 0, v_fType_x3f_302_);
lean_ctor_set(v___x_311_, 1, v_j_303_);
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_310_);
lean_ctor_set(v___x_312_, 1, v___x_311_);
v___x_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
v___x_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0___boxed(lean_object* v_fst_315_, lean_object* v_a_316_, lean_object* v_____r_317_, lean_object* v_fType_x3f_318_, lean_object* v_j_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_315_, v_a_316_, v_____r_317_, v_fType_x3f_318_, v_j_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0(lean_object* v_xs_327_, uint8_t v_isType_328_, lean_object* v_e_329_, lean_object* v_a_330_, lean_object* v_b_331_, lean_object* v_x_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = lean_array_push(v_xs_327_, v_x_332_);
if (v_isType_328_ == 0)
{
uint8_t v___x_340_; lean_object* v___x_341_; 
v___x_340_ = l_Lean_Expr_isForall(v_e_329_);
v___x_341_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_330_, v___x_339_, v___x_340_, v_b_331_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
return v___x_341_;
}
else
{
lean_object* v___x_342_; 
v___x_342_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_330_, v___x_339_, v_isType_328_, v_b_331_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
return v___x_342_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0___boxed(lean_object* v_xs_343_, lean_object* v_isType_344_, lean_object* v_e_345_, lean_object* v_a_346_, lean_object* v_b_347_, lean_object* v_x_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
uint8_t v_isType_boxed_355_; lean_object* v_res_356_; 
v_isType_boxed_355_ = lean_unbox(v_isType_344_);
v_res_356_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0(v_xs_343_, v_isType_boxed_355_, v_e_345_, v_a_346_, v_b_347_, v_x_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v_e_345_);
return v_res_356_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__0));
v___x_359_ = l_Lean_stringToMessageData(v___x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1___boxed(lean_object* v_xs_360_, lean_object* v_a_361_, lean_object* v_isType_362_, lean_object* v_body_363_, lean_object* v_x_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
uint8_t v_isType_boxed_371_; lean_object* v_res_372_; 
v_isType_boxed_371_ = lean_unbox(v_isType_362_);
v_res_372_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1(v_xs_360_, v_a_361_, v_isType_boxed_371_, v_body_363_, v_x_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
return v_res_372_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__0));
v___x_377_ = l_Lean_stringToMessageData(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__2));
v___x_380_ = l_Lean_stringToMessageData(v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(lean_object* v_a_381_, uint8_t v___x_382_, lean_object* v_a_383_, lean_object* v_as_384_, size_t v_sz_385_, size_t v_i_386_, lean_object* v_b_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v___y_395_; uint8_t v___x_417_; 
v___x_417_ = lean_usize_dec_lt(v_i_386_, v_sz_385_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; 
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v___x_418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_418_, 0, v_b_387_);
return v___x_418_;
}
else
{
lean_object* v_snd_419_; lean_object* v_fst_420_; lean_object* v_fst_421_; lean_object* v_snd_422_; lean_object* v_a_423_; lean_object* v___x_424_; 
v_snd_419_ = lean_ctor_get(v_b_387_, 1);
lean_inc(v_snd_419_);
v_fst_420_ = lean_ctor_get(v_b_387_, 0);
lean_inc(v_fst_420_);
lean_dec_ref(v_b_387_);
v_fst_421_ = lean_ctor_get(v_snd_419_, 0);
lean_inc(v_fst_421_);
v_snd_422_ = lean_ctor_get(v_snd_419_, 1);
lean_inc(v_snd_422_);
lean_dec(v_snd_419_);
v_a_423_ = lean_array_uget_borrowed(v_as_384_, v_i_386_);
lean_inc(v_a_423_);
lean_inc_ref(v_a_381_);
v___x_424_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_381_, v_a_423_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_);
if (lean_obj_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v_fType_x3f_438_; lean_object* v_j_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___x_447_; lean_object* v___y_449_; lean_object* v_j_450_; lean_object* v_fType_451_; lean_object* v___y_452_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v_fType_x3f_504_; lean_object* v_val_505_; lean_object* v_j_506_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; 
v_a_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_424_, 1);
v___x_447_ = lean_array_get_size(v_fst_420_);
if (lean_obj_tag(v_fst_421_) == 0)
{
if (v___x_382_ == 0)
{
v_fType_x3f_438_ = v_fst_421_;
v_j_439_ = v_snd_422_;
v___y_440_ = v___y_388_;
v___y_441_ = v___y_389_;
v___y_442_ = v___y_390_;
v___y_443_ = v___y_391_;
v___y_444_ = v___y_392_;
goto v___jp_437_;
}
else
{
uint8_t v___x_524_; 
v___x_524_ = l_Lean_Expr_hasLooseBVars(v_a_423_);
if (v___x_524_ == 0)
{
v_fType_x3f_438_ = v_fst_421_;
v_j_439_ = v_snd_422_;
v___y_440_ = v___y_388_;
v___y_441_ = v___y_389_;
v___y_442_ = v___y_390_;
v___y_443_ = v___y_391_;
v___y_444_ = v___y_392_;
goto v___jp_437_;
}
else
{
lean_object* v___x_525_; lean_object* v___x_526_; 
lean_dec(v_snd_422_);
lean_inc_ref(v_a_383_);
v___x_525_ = l_Lean_mkAppN(v_a_383_, v_fst_420_);
v___x_526_ = lean_infer_type(v___x_525_, v___y_389_, v___y_390_, v___y_391_, v___y_392_);
if (lean_obj_tag(v___x_526_) == 0)
{
lean_object* v_a_527_; lean_object* v___x_528_; 
v_a_527_ = lean_ctor_get(v___x_526_, 0);
lean_inc_n(v_a_527_, 2);
lean_dec_ref_known(v___x_526_, 1);
v___x_528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_528_, 0, v_a_527_);
v_fType_x3f_504_ = v___x_528_;
v_val_505_ = v_a_527_;
v_j_506_ = v___x_447_;
v___y_507_ = v___y_388_;
v___y_508_ = v___y_389_;
v___y_509_ = v___y_390_;
v___y_510_ = v___y_391_;
v___y_511_ = v___y_392_;
goto v___jp_503_;
}
else
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
lean_dec(v_a_425_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_529_ = lean_ctor_get(v___x_526_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_526_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_526_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
}
}
}
else
{
lean_object* v_val_537_; 
v_val_537_ = lean_ctor_get(v_fst_421_, 0);
lean_inc(v_val_537_);
v_fType_x3f_504_ = v_fst_421_;
v_val_505_ = v_val_537_;
v_j_506_ = v_snd_422_;
v___y_507_ = v___y_388_;
v___y_508_ = v___y_389_;
v___y_509_ = v___y_390_;
v___y_510_ = v___y_391_;
v___y_511_ = v___y_392_;
goto v___jp_503_;
}
v___jp_426_:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_434_, 0, v___y_427_);
v___x_435_ = lean_box(0);
v___x_436_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_420_, v_a_425_, v___x_435_, v___x_434_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v___y_395_ = v___x_436_;
goto v___jp_394_;
}
v___jp_437_:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = lean_box(0);
v___x_446_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_420_, v_a_425_, v___x_445_, v_fType_x3f_438_, v_j_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_);
v___y_395_ = v___x_446_;
goto v___jp_394_;
}
v___jp_448_:
{
if (lean_obj_tag(v_fType_451_) == 7)
{
lean_object* v_binderType_457_; lean_object* v_body_458_; lean_object* v___x_459_; 
lean_dec(v___y_449_);
v_binderType_457_ = lean_ctor_get(v_fType_451_, 1);
lean_inc_ref(v_binderType_457_);
v_body_458_ = lean_ctor_get(v_fType_451_, 2);
lean_inc_ref(v_body_458_);
lean_dec_ref_known(v_fType_451_, 3);
lean_inc(v_a_425_);
v___x_459_ = lean_infer_type(v_a_425_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
if (lean_obj_tag(v___x_459_) == 0)
{
lean_object* v_a_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v_a_460_ = lean_ctor_get(v___x_459_, 0);
lean_inc(v_a_460_);
lean_dec_ref_known(v___x_459_, 1);
v___x_461_ = lean_expr_instantiate_rev_range(v_binderType_457_, v_j_450_, v___x_447_, v_fst_420_);
lean_dec_ref(v_binderType_457_);
v___x_462_ = l_Lean_Meta_isExprDefEq(v___x_461_, v_a_460_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
if (lean_obj_tag(v___x_462_) == 0)
{
lean_object* v_a_463_; uint8_t v___x_464_; 
v_a_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_a_463_);
lean_dec_ref_known(v___x_462_, 1);
v___x_464_ = lean_unbox(v_a_463_);
lean_dec(v_a_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__1);
v___x_466_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_465_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
if (lean_obj_tag(v___x_466_) == 0)
{
lean_dec_ref_known(v___x_466_, 1);
v___y_427_ = v_body_458_;
v___y_428_ = v_j_450_;
v___y_429_ = v___y_452_;
v___y_430_ = v___y_453_;
v___y_431_ = v___y_454_;
v___y_432_ = v___y_455_;
v___y_433_ = v___y_456_;
goto v___jp_426_;
}
else
{
lean_object* v_a_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_474_; 
lean_dec_ref(v_body_458_);
lean_dec(v_j_450_);
lean_dec(v_a_425_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_467_ = lean_ctor_get(v___x_466_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_474_ == 0)
{
v___x_469_ = v___x_466_;
v_isShared_470_ = v_isSharedCheck_474_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_a_467_);
lean_dec(v___x_466_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_474_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_472_; 
if (v_isShared_470_ == 0)
{
v___x_472_ = v___x_469_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_a_467_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
}
}
else
{
v___y_427_ = v_body_458_;
v___y_428_ = v_j_450_;
v___y_429_ = v___y_452_;
v___y_430_ = v___y_453_;
v___y_431_ = v___y_454_;
v___y_432_ = v___y_455_;
v___y_433_ = v___y_456_;
goto v___jp_426_;
}
}
else
{
lean_object* v_a_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_482_; 
lean_dec_ref(v_body_458_);
lean_dec(v_j_450_);
lean_dec(v_a_425_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_475_ = lean_ctor_get(v___x_462_, 0);
v_isSharedCheck_482_ = !lean_is_exclusive(v___x_462_);
if (v_isSharedCheck_482_ == 0)
{
v___x_477_ = v___x_462_;
v_isShared_478_ = v_isSharedCheck_482_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_a_475_);
lean_dec(v___x_462_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_482_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___x_480_; 
if (v_isShared_478_ == 0)
{
v___x_480_ = v___x_477_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v_a_475_);
v___x_480_ = v_reuseFailAlloc_481_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
return v___x_480_;
}
}
}
}
else
{
lean_object* v_a_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_490_; 
lean_dec_ref(v_body_458_);
lean_dec_ref(v_binderType_457_);
lean_dec(v_j_450_);
lean_dec(v_a_425_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_483_ = lean_ctor_get(v___x_459_, 0);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_459_);
if (v_isSharedCheck_490_ == 0)
{
v___x_485_ = v___x_459_;
v_isShared_486_ = v_isSharedCheck_490_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_a_483_);
lean_dec(v___x_459_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_490_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_488_; 
if (v_isShared_486_ == 0)
{
v___x_488_ = v___x_485_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_a_483_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
return v___x_488_;
}
}
}
}
else
{
lean_object* v___x_491_; lean_object* v___x_492_; 
lean_dec_ref(v_fType_451_);
v___x_491_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___closed__3);
v___x_492_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_491_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
if (lean_obj_tag(v___x_492_) == 0)
{
lean_object* v_a_493_; lean_object* v___x_494_; 
v_a_493_ = lean_ctor_get(v___x_492_, 0);
lean_inc(v_a_493_);
lean_dec_ref_known(v___x_492_, 1);
v___x_494_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___lam__0(v_fst_420_, v_a_425_, v_a_493_, v___y_449_, v_j_450_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
v___y_395_ = v___x_494_;
goto v___jp_394_;
}
else
{
lean_object* v_a_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_502_; 
lean_dec(v_j_450_);
lean_dec(v___y_449_);
lean_dec(v_a_425_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_495_ = lean_ctor_get(v___x_492_, 0);
v_isSharedCheck_502_ = !lean_is_exclusive(v___x_492_);
if (v_isSharedCheck_502_ == 0)
{
v___x_497_ = v___x_492_;
v_isShared_498_ = v_isSharedCheck_502_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_a_495_);
lean_dec(v___x_492_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_502_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_500_; 
if (v_isShared_498_ == 0)
{
v___x_500_ = v___x_497_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_a_495_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
}
}
}
}
}
v___jp_503_:
{
uint8_t v___x_512_; 
v___x_512_ = l_Lean_Expr_isForall(v_val_505_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_expr_instantiate_rev_range(v_val_505_, v_j_506_, v___x_447_, v_fst_420_);
lean_dec(v_j_506_);
lean_dec_ref(v_val_505_);
v___x_514_ = lean_whnf(v___x_513_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
if (lean_obj_tag(v___x_514_) == 0)
{
lean_object* v_a_515_; 
v_a_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_a_515_);
lean_dec_ref_known(v___x_514_, 1);
v___y_449_ = v_fType_x3f_504_;
v_j_450_ = v___x_447_;
v_fType_451_ = v_a_515_;
v___y_452_ = v___y_507_;
v___y_453_ = v___y_508_;
v___y_454_ = v___y_509_;
v___y_455_ = v___y_510_;
v___y_456_ = v___y_511_;
goto v___jp_448_;
}
else
{
lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
lean_dec(v_fType_x3f_504_);
lean_dec(v_a_425_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_516_ = lean_ctor_get(v___x_514_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_514_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_514_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_dec(v___x_514_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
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
return v___x_521_;
}
}
}
}
else
{
v___y_449_ = v_fType_x3f_504_;
v_j_450_ = v_j_506_;
v_fType_451_ = v_val_505_;
v___y_452_ = v___y_507_;
v___y_453_ = v___y_508_;
v___y_454_ = v___y_509_;
v___y_455_ = v___y_510_;
v___y_456_ = v___y_511_;
goto v___jp_448_;
}
}
}
else
{
lean_object* v_a_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_545_; 
lean_dec(v_snd_422_);
lean_dec(v_fst_421_);
lean_dec(v_fst_420_);
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_538_ = lean_ctor_get(v___x_424_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_545_ == 0)
{
v___x_540_ = v___x_424_;
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_a_538_);
lean_dec(v___x_424_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_543_; 
if (v_isShared_541_ == 0)
{
v___x_543_ = v___x_540_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_a_538_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
}
v___jp_394_:
{
if (lean_obj_tag(v___y_395_) == 0)
{
lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_408_; 
v_a_396_ = lean_ctor_get(v___y_395_, 0);
v_isSharedCheck_408_ = !lean_is_exclusive(v___y_395_);
if (v_isSharedCheck_408_ == 0)
{
v___x_398_ = v___y_395_;
v_isShared_399_ = v_isSharedCheck_408_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_dec(v___y_395_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_408_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
if (lean_obj_tag(v_a_396_) == 0)
{
lean_object* v_a_400_; lean_object* v___x_402_; 
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_400_ = lean_ctor_get(v_a_396_, 0);
lean_inc(v_a_400_);
lean_dec_ref_known(v_a_396_, 1);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v_a_400_);
v___x_402_ = v___x_398_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_400_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
else
{
lean_object* v_a_404_; size_t v___x_405_; size_t v___x_406_; 
lean_del_object(v___x_398_);
v_a_404_ = lean_ctor_get(v_a_396_, 0);
lean_inc(v_a_404_);
lean_dec_ref_known(v_a_396_, 1);
v___x_405_ = ((size_t)1ULL);
v___x_406_ = lean_usize_add(v_i_386_, v___x_405_);
v_i_386_ = v___x_406_;
v_b_387_ = v_a_404_;
goto _start;
}
}
}
else
{
lean_object* v_a_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_416_; 
lean_dec_ref(v_a_383_);
lean_dec_ref(v_a_381_);
v_a_409_ = lean_ctor_get(v___y_395_, 0);
v_isSharedCheck_416_ = !lean_is_exclusive(v___y_395_);
if (v_isSharedCheck_416_ == 0)
{
v___x_411_ = v___y_395_;
v_isShared_412_ = v_isSharedCheck_416_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_a_409_);
lean_dec(v___y_395_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_416_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_414_; 
if (v_isShared_412_ == 0)
{
v___x_414_ = v___x_411_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v_a_409_);
v___x_414_ = v_reuseFailAlloc_415_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
return v___x_414_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(lean_object* v_a_546_, uint8_t v___x_547_, lean_object* v_f_548_, lean_object* v_args_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v___x_556_; 
lean_inc_ref(v_f_548_);
lean_inc_ref(v_a_546_);
v___x_556_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_546_, v_f_548_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
if (lean_obj_tag(v___x_556_) == 0)
{
lean_object* v_a_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v_fType_x3f_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; uint8_t v___x_591_; 
v_a_557_ = lean_ctor_get(v___x_556_, 0);
lean_inc(v_a_557_);
lean_dec_ref_known(v___x_556_, 1);
v___x_558_ = lean_array_get_size(v_args_549_);
v___x_559_ = lean_mk_empty_array_with_capacity(v___x_558_);
v___x_591_ = l_Lean_Expr_hasLooseBVars(v_f_548_);
lean_dec_ref(v_f_548_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; 
v___x_592_ = lean_box(0);
v_fType_x3f_561_ = v___x_592_;
v___y_562_ = v___y_550_;
v___y_563_ = v___y_551_;
v___y_564_ = v___y_552_;
v___y_565_ = v___y_553_;
v___y_566_ = v___y_554_;
goto v___jp_560_;
}
else
{
lean_object* v___x_593_; 
lean_inc(v_a_557_);
v___x_593_ = lean_infer_type(v_a_557_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
if (lean_obj_tag(v___x_593_) == 0)
{
lean_object* v_a_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_601_; 
v_a_594_ = lean_ctor_get(v___x_593_, 0);
v_isSharedCheck_601_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_601_ == 0)
{
v___x_596_ = v___x_593_;
v_isShared_597_ = v_isSharedCheck_601_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_a_594_);
lean_dec(v___x_593_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_601_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_599_; 
if (v_isShared_597_ == 0)
{
lean_ctor_set_tag(v___x_596_, 1);
v___x_599_ = v___x_596_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_a_594_);
v___x_599_ = v_reuseFailAlloc_600_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
v_fType_x3f_561_ = v___x_599_;
v___y_562_ = v___y_550_;
v___y_563_ = v___y_551_;
v___y_564_ = v___y_552_;
v___y_565_ = v___y_553_;
v___y_566_ = v___y_554_;
goto v___jp_560_;
}
}
}
else
{
lean_dec_ref(v___x_559_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_546_);
return v___x_593_;
}
}
v___jp_560_:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; size_t v_sz_570_; size_t v___x_571_; lean_object* v___x_572_; 
v___x_567_ = lean_unsigned_to_nat(0u);
v___x_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_568_, 0, v_fType_x3f_561_);
lean_ctor_set(v___x_568_, 1, v___x_567_);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_559_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
v_sz_570_ = lean_array_size(v_args_549_);
v___x_571_ = ((size_t)0ULL);
lean_inc(v_a_557_);
v___x_572_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(v_a_546_, v___x_547_, v_a_557_, v_args_549_, v_sz_570_, v___x_571_, v___x_569_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_);
if (lean_obj_tag(v___x_572_) == 0)
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_582_; 
v_a_573_ = lean_ctor_get(v___x_572_, 0);
v_isSharedCheck_582_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_582_ == 0)
{
v___x_575_ = v___x_572_;
v_isShared_576_ = v_isSharedCheck_582_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v___x_572_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_582_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v_fst_577_; lean_object* v___x_578_; lean_object* v___x_580_; 
v_fst_577_ = lean_ctor_get(v_a_573_, 0);
lean_inc(v_fst_577_);
lean_dec(v_a_573_);
v___x_578_ = l_Lean_mkAppN(v_a_557_, v_fst_577_);
lean_dec(v_fst_577_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_578_);
v___x_580_ = v___x_575_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_578_);
v___x_580_ = v_reuseFailAlloc_581_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
return v___x_580_;
}
}
}
else
{
lean_object* v_a_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_590_; 
lean_dec(v_a_557_);
v_a_583_ = lean_ctor_get(v___x_572_, 0);
v_isSharedCheck_590_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_590_ == 0)
{
v___x_585_ = v___x_572_;
v_isShared_586_ = v_isSharedCheck_590_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_a_583_);
lean_dec(v___x_572_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_590_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_588_; 
if (v_isShared_586_ == 0)
{
v___x_588_ = v___x_585_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_a_583_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
}
}
else
{
lean_dec_ref(v_f_548_);
lean_dec_ref(v_a_546_);
return v___x_556_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2(void){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_603_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__1));
v___x_604_ = l_Lean_stringToMessageData(v___x_603_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(lean_object* v_a_605_, lean_object* v_e_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_){
_start:
{
lean_object* v_r_614_; lean_object* v___y_615_; lean_object* v___y_621_; lean_object* v___y_622_; lean_object* v___y_623_; lean_object* v___y_624_; lean_object* v___y_625_; lean_object* v___y_639_; uint8_t v___x_641_; 
v___x_641_ = l_Lean_Expr_hasLooseBVars(v_e_606_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; 
lean_dec_ref(v_a_605_);
v___x_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_642_, 0, v_e_606_);
return v___x_642_;
}
else
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = lean_st_ref_get(v_a_607_);
v___x_644_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(v___x_643_, v_e_606_);
lean_dec(v___x_643_);
if (lean_obj_tag(v___x_644_) == 1)
{
lean_object* v_val_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_652_; 
lean_dec_ref(v_e_606_);
lean_dec_ref(v_a_605_);
v_val_645_ = lean_ctor_get(v___x_644_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v___x_644_);
if (v_isSharedCheck_652_ == 0)
{
v___x_647_ = v___x_644_;
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_val_645_);
lean_dec(v___x_644_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_650_; 
if (v_isShared_648_ == 0)
{
lean_ctor_set_tag(v___x_647_, 0);
v___x_650_ = v___x_647_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_val_645_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
else
{
lean_dec(v___x_644_);
switch(lean_obj_tag(v_e_606_))
{
case 0:
{
v_r_614_ = v_a_605_;
v___y_615_ = v_a_607_;
goto v___jp_613_;
}
case 5:
{
lean_object* v___x_653_; uint8_t v___x_654_; 
v___x_653_ = l_Lean_Expr_getAppFn(v_e_606_);
v___x_654_ = l_Lean_Expr_isApp(v_e_606_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0));
v___x_656_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(v_a_605_, v___x_641_, v___x_653_, v___x_655_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
v___y_639_ = v___x_656_;
goto v___jp_638_;
}
else
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_657_ = l_Lean_Expr_getAppNumArgs(v_e_606_);
v___x_658_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_657_, v_e_606_);
lean_dec(v___x_657_);
v___x_659_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(v_a_605_, v___x_641_, v___x_653_, v___x_658_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
lean_dec_ref(v___x_658_);
v___y_639_ = v___x_659_;
goto v___jp_638_;
}
}
case 10:
{
lean_object* v_data_660_; lean_object* v_expr_661_; lean_object* v___x_662_; 
v_data_660_ = lean_ctor_get(v_e_606_, 0);
v_expr_661_ = lean_ctor_get(v_e_606_, 1);
lean_inc_ref(v_expr_661_);
v___x_662_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_605_, v_expr_661_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
if (lean_obj_tag(v___x_662_) == 0)
{
lean_object* v_a_663_; lean_object* v___x_664_; 
v_a_663_ = lean_ctor_get(v___x_662_, 0);
lean_inc(v_a_663_);
lean_dec_ref_known(v___x_662_, 1);
lean_inc(v_data_660_);
v___x_664_ = l_Lean_Expr_mdata___override(v_data_660_, v_a_663_);
v_r_614_ = v___x_664_;
v___y_615_ = v_a_607_;
goto v___jp_613_;
}
else
{
lean_dec_ref_known(v_e_606_, 2);
return v___x_662_;
}
}
case 11:
{
lean_object* v_typeName_665_; lean_object* v_idx_666_; lean_object* v_struct_667_; lean_object* v___x_668_; 
v_typeName_665_ = lean_ctor_get(v_e_606_, 0);
v_idx_666_ = lean_ctor_get(v_e_606_, 1);
v_struct_667_ = lean_ctor_get(v_e_606_, 2);
lean_inc_ref(v_struct_667_);
v___x_668_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_605_, v_struct_667_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
if (lean_obj_tag(v___x_668_) == 0)
{
lean_object* v_a_669_; lean_object* v___x_670_; 
v_a_669_ = lean_ctor_get(v___x_668_, 0);
lean_inc_n(v_a_669_, 2);
lean_dec_ref_known(v___x_668_, 1);
lean_inc(v_idx_666_);
lean_inc(v_typeName_665_);
v___x_670_ = l_Lean_Meta_checkProj(v_typeName_665_, v_idx_666_, v_a_669_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
if (lean_obj_tag(v___x_670_) == 0)
{
lean_object* v___x_671_; 
lean_dec_ref_known(v___x_670_, 1);
lean_inc(v_idx_666_);
lean_inc(v_typeName_665_);
v___x_671_ = l_Lean_Expr_proj___override(v_typeName_665_, v_idx_666_, v_a_669_);
v_r_614_ = v___x_671_;
v___y_615_ = v_a_607_;
goto v___jp_613_;
}
else
{
lean_object* v_a_672_; lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_679_; 
lean_dec(v_a_669_);
lean_dec_ref_known(v_e_606_, 3);
v_a_672_ = lean_ctor_get(v___x_670_, 0);
v_isSharedCheck_679_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_679_ == 0)
{
v___x_674_ = v___x_670_;
v_isShared_675_ = v_isSharedCheck_679_;
goto v_resetjp_673_;
}
else
{
lean_inc(v_a_672_);
lean_dec(v___x_670_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_679_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v___x_677_; 
if (v_isShared_675_ == 0)
{
v___x_677_ = v___x_674_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v_a_672_);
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
else
{
lean_dec_ref_known(v_e_606_, 3);
return v___x_668_;
}
}
case 6:
{
v___y_621_ = v_a_607_;
v___y_622_ = v_a_608_;
v___y_623_ = v_a_609_;
v___y_624_ = v_a_610_;
v___y_625_ = v_a_611_;
goto v___jp_620_;
}
case 7:
{
v___y_621_ = v_a_607_;
v___y_622_ = v_a_608_;
v___y_623_ = v_a_609_;
v___y_624_ = v_a_610_;
v___y_625_ = v_a_611_;
goto v___jp_620_;
}
case 8:
{
lean_object* v___x_680_; uint8_t v___x_681_; lean_object* v___x_682_; 
v___x_680_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0));
v___x_681_ = 0;
lean_inc_ref(v_e_606_);
lean_inc_ref(v_a_605_);
v___x_682_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_605_, v___x_680_, v___x_681_, v_e_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
if (lean_obj_tag(v___x_682_) == 0)
{
lean_object* v___x_683_; 
lean_dec_ref_known(v___x_682_, 1);
v___x_683_ = lean_expr_instantiate1(v_e_606_, v_a_605_);
lean_dec_ref(v_a_605_);
v_r_614_ = v___x_683_;
v___y_615_ = v_a_607_;
goto v___jp_613_;
}
else
{
lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_691_; 
lean_dec_ref_known(v_e_606_, 4);
lean_dec_ref(v_a_605_);
v_a_684_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_691_ == 0)
{
v___x_686_ = v___x_682_;
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_dec(v___x_682_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_689_; 
if (v_isShared_687_ == 0)
{
v___x_689_ = v___x_686_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_a_684_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
default: 
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec_ref(v_a_605_);
v___x_692_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__2);
v___x_693_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_692_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
if (lean_obj_tag(v___x_693_) == 0)
{
lean_object* v_a_694_; 
v_a_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_a_694_);
lean_dec_ref_known(v___x_693_, 1);
v_r_614_ = v_a_694_;
v___y_615_ = v_a_607_;
goto v___jp_613_;
}
else
{
lean_dec_ref(v_e_606_);
return v___x_693_;
}
}
}
}
}
v___jp_613_:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_616_ = lean_st_ref_take(v___y_615_);
lean_inc_ref(v_r_614_);
v___x_617_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(v___x_616_, v_e_606_, v_r_614_);
v___x_618_ = lean_st_ref_put(v___y_615_, v___x_617_);
v___x_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_619_, 0, v_r_614_);
return v___x_619_;
}
v___jp_620_:
{
lean_object* v___x_626_; uint8_t v___x_627_; lean_object* v___x_628_; 
v___x_626_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___closed__0));
v___x_627_ = 0;
lean_inc_ref(v_e_606_);
lean_inc_ref(v_a_605_);
v___x_628_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_605_, v___x_626_, v___x_627_, v_e_606_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
if (lean_obj_tag(v___x_628_) == 0)
{
lean_object* v___x_629_; 
lean_dec_ref_known(v___x_628_, 1);
v___x_629_ = lean_expr_instantiate1(v_e_606_, v_a_605_);
lean_dec_ref(v_a_605_);
v_r_614_ = v___x_629_;
v___y_615_ = v___y_621_;
goto v___jp_613_;
}
else
{
lean_object* v_a_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_637_; 
lean_dec_ref(v_e_606_);
lean_dec_ref(v_a_605_);
v_a_630_ = lean_ctor_get(v___x_628_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_637_ == 0)
{
v___x_632_ = v___x_628_;
v_isShared_633_ = v_isSharedCheck_637_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_a_630_);
lean_dec(v___x_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_637_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_635_; 
if (v_isShared_633_ == 0)
{
v___x_635_ = v___x_632_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v_a_630_);
v___x_635_ = v_reuseFailAlloc_636_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
return v___x_635_;
}
}
}
}
v___jp_638_:
{
if (lean_obj_tag(v___y_639_) == 0)
{
lean_object* v_a_640_; 
v_a_640_ = lean_ctor_get(v___y_639_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v___y_639_, 1);
v_r_614_ = v_a_640_;
v___y_615_ = v_a_607_;
goto v___jp_613_;
}
else
{
lean_dec_ref(v_e_606_);
return v___y_639_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__2));
v___x_697_ = l_Lean_stringToMessageData(v___x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(lean_object* v_a_698_, lean_object* v_xs_699_, uint8_t v_isType_700_, lean_object* v_e_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_){
_start:
{
lean_object* v___y_709_; lean_object* v___y_710_; uint8_t v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v_n_721_; lean_object* v_d_722_; lean_object* v_b_723_; uint8_t v_bi_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; 
switch(lean_obj_tag(v_e_701_))
{
case 6:
{
lean_object* v_binderName_736_; lean_object* v_binderType_737_; lean_object* v_body_738_; uint8_t v_binderInfo_739_; 
v_binderName_736_ = lean_ctor_get(v_e_701_, 0);
v_binderType_737_ = lean_ctor_get(v_e_701_, 1);
v_body_738_ = lean_ctor_get(v_e_701_, 2);
v_binderInfo_739_ = lean_ctor_get_uint8(v_e_701_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_738_);
lean_inc_ref(v_binderType_737_);
lean_inc(v_binderName_736_);
v_n_721_ = v_binderName_736_;
v_d_722_ = v_binderType_737_;
v_b_723_ = v_body_738_;
v_bi_724_ = v_binderInfo_739_;
v___y_725_ = v_a_702_;
v___y_726_ = v_a_703_;
v___y_727_ = v_a_704_;
v___y_728_ = v_a_705_;
v___y_729_ = v_a_706_;
goto v___jp_720_;
}
case 7:
{
lean_object* v_binderName_740_; lean_object* v_binderType_741_; lean_object* v_body_742_; uint8_t v_binderInfo_743_; 
v_binderName_740_ = lean_ctor_get(v_e_701_, 0);
v_binderType_741_ = lean_ctor_get(v_e_701_, 1);
v_body_742_ = lean_ctor_get(v_e_701_, 2);
v_binderInfo_743_ = lean_ctor_get_uint8(v_e_701_, sizeof(void*)*3 + 8);
lean_inc_ref(v_body_742_);
lean_inc_ref(v_binderType_741_);
lean_inc(v_binderName_740_);
v_n_721_ = v_binderName_740_;
v_d_722_ = v_binderType_741_;
v_b_723_ = v_body_742_;
v_bi_724_ = v_binderInfo_743_;
v___y_725_ = v_a_702_;
v___y_726_ = v_a_703_;
v___y_727_ = v_a_704_;
v___y_728_ = v_a_705_;
v___y_729_ = v_a_706_;
goto v___jp_720_;
}
case 8:
{
lean_object* v_declName_744_; lean_object* v_type_745_; lean_object* v_value_746_; lean_object* v_body_747_; uint8_t v_nondep_748_; lean_object* v___x_749_; lean_object* v___f_750_; lean_object* v_t_751_; lean_object* v_v_752_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; uint8_t v___x_764_; 
v_declName_744_ = lean_ctor_get(v_e_701_, 0);
lean_inc(v_declName_744_);
v_type_745_ = lean_ctor_get(v_e_701_, 1);
lean_inc_ref(v_type_745_);
v_value_746_ = lean_ctor_get(v_e_701_, 2);
lean_inc_ref(v_value_746_);
v_body_747_ = lean_ctor_get(v_e_701_, 3);
lean_inc_ref(v_body_747_);
v_nondep_748_ = lean_ctor_get_uint8(v_e_701_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_701_, 4);
v___x_749_ = lean_box(v_isType_700_);
lean_inc_ref(v_xs_699_);
v___f_750_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1___boxed), 11, 4);
lean_closure_set(v___f_750_, 0, v_xs_699_);
lean_closure_set(v___f_750_, 1, v_a_698_);
lean_closure_set(v___f_750_, 2, v___x_749_);
lean_closure_set(v___f_750_, 3, v_body_747_);
v_t_751_ = lean_expr_instantiate_rev(v_type_745_, v_xs_699_);
lean_dec_ref(v_type_745_);
v_v_752_ = lean_expr_instantiate_rev(v_value_746_, v_xs_699_);
lean_dec_ref(v_xs_699_);
lean_dec_ref(v_value_746_);
v___x_764_ = l_Lean_Expr_hasLooseBVars(v_t_751_);
if (v___x_764_ == 0)
{
uint8_t v___x_765_; 
v___x_765_ = l_Lean_Expr_hasLooseBVars(v_v_752_);
if (v___x_765_ == 0)
{
v___y_754_ = v_a_702_;
v___y_755_ = v_a_703_;
v___y_756_ = v_a_704_;
v___y_757_ = v_a_705_;
v___y_758_ = v_a_706_;
goto v___jp_753_;
}
else
{
goto v___jp_761_;
}
}
else
{
goto v___jp_761_;
}
v___jp_753_:
{
uint8_t v___x_759_; lean_object* v___x_760_; 
v___x_759_ = 0;
v___x_760_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(v_declName_744_, v_t_751_, v_v_752_, v___f_750_, v_nondep_748_, v___x_759_, v___y_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_);
return v___x_760_;
}
v___jp_761_:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1);
v___x_763_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_762_, v_a_703_, v_a_704_, v_a_705_, v_a_706_);
if (lean_obj_tag(v___x_763_) == 0)
{
lean_dec_ref_known(v___x_763_, 1);
v___y_754_ = v_a_702_;
v___y_755_ = v_a_703_;
v___y_756_ = v_a_704_;
v___y_757_ = v_a_705_;
v___y_758_ = v_a_706_;
goto v___jp_753_;
}
else
{
lean_dec_ref(v_v_752_);
lean_dec_ref(v_t_751_);
lean_dec_ref(v___f_750_);
lean_dec(v_declName_744_);
return v___x_763_;
}
}
}
default: 
{
lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_766_ = lean_expr_instantiate_rev(v_e_701_, v_xs_699_);
lean_dec_ref(v_xs_699_);
lean_dec_ref(v_e_701_);
v___x_767_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_698_, v___x_766_, v_a_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_);
if (lean_obj_tag(v___x_767_) == 0)
{
if (v_isType_700_ == 0)
{
lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_775_; 
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_775_ == 0)
{
lean_object* v_unused_776_; 
v_unused_776_ = lean_ctor_get(v___x_767_, 0);
lean_dec(v_unused_776_);
v___x_769_ = v___x_767_;
v_isShared_770_ = v_isSharedCheck_775_;
goto v_resetjp_768_;
}
else
{
lean_dec(v___x_767_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_775_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; lean_object* v___x_773_; 
v___x_771_ = lean_box(0);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 0, v___x_771_);
v___x_773_ = v___x_769_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_771_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
else
{
lean_object* v_a_777_; lean_object* v___x_778_; 
v_a_777_ = lean_ctor_get(v___x_767_, 0);
lean_inc(v_a_777_);
lean_dec_ref_known(v___x_767_, 1);
v___x_778_ = lean_infer_type(v_a_777_, v_a_703_, v_a_704_, v_a_705_, v_a_706_);
if (lean_obj_tag(v___x_778_) == 0)
{
lean_object* v_a_779_; lean_object* v___x_780_; 
v_a_779_ = lean_ctor_get(v___x_778_, 0);
lean_inc(v_a_779_);
lean_dec_ref_known(v___x_778_, 1);
v___x_780_ = lean_whnf(v_a_779_, v_a_703_, v_a_704_, v_a_705_, v_a_706_);
if (lean_obj_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_792_; 
v_a_781_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_792_ == 0)
{
v___x_783_ = v___x_780_;
v_isShared_784_ = v_isSharedCheck_792_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_a_781_);
lean_dec(v___x_780_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_792_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
uint8_t v___x_785_; 
v___x_785_ = l_Lean_Expr_isSort(v_a_781_);
lean_dec(v_a_781_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; lean_object* v___x_787_; 
lean_del_object(v___x_783_);
v___x_786_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__3);
v___x_787_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_786_, v_a_703_, v_a_704_, v_a_705_, v_a_706_);
return v___x_787_;
}
else
{
lean_object* v___x_788_; lean_object* v___x_790_; 
v___x_788_ = lean_box(0);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_788_);
v___x_790_ = v___x_783_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_788_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
else
{
lean_object* v_a_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_800_; 
v_a_793_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_800_ == 0)
{
v___x_795_ = v___x_780_;
v_isShared_796_ = v_isSharedCheck_800_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_a_793_);
lean_dec(v___x_780_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_800_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_798_; 
if (v_isShared_796_ == 0)
{
v___x_798_ = v___x_795_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_a_793_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
else
{
lean_object* v_a_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_808_; 
v_a_801_ = lean_ctor_get(v___x_778_, 0);
v_isSharedCheck_808_ = !lean_is_exclusive(v___x_778_);
if (v_isSharedCheck_808_ == 0)
{
v___x_803_ = v___x_778_;
v_isShared_804_ = v_isSharedCheck_808_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_a_801_);
lean_dec(v___x_778_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_808_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_806_; 
if (v_isShared_804_ == 0)
{
v___x_806_ = v___x_803_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v_a_801_);
v___x_806_ = v_reuseFailAlloc_807_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
return v___x_806_;
}
}
}
}
}
else
{
lean_object* v_a_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_816_; 
v_a_809_ = lean_ctor_get(v___x_767_, 0);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_816_ == 0)
{
v___x_811_ = v___x_767_;
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_a_809_);
lean_dec(v___x_767_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_814_; 
if (v_isShared_812_ == 0)
{
v___x_814_ = v___x_811_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_a_809_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
}
}
}
v___jp_708_:
{
uint8_t v___x_718_; lean_object* v___x_719_; 
v___x_718_ = 0;
v___x_719_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(v___y_709_, v___y_711_, v___y_710_, v___y_712_, v___x_718_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
return v___x_719_;
}
v___jp_720_:
{
lean_object* v___x_730_; lean_object* v___f_731_; lean_object* v_d_732_; uint8_t v___x_733_; 
v___x_730_ = lean_box(v_isType_700_);
lean_inc_ref(v_xs_699_);
v___f_731_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__0___boxed), 12, 5);
lean_closure_set(v___f_731_, 0, v_xs_699_);
lean_closure_set(v___f_731_, 1, v___x_730_);
lean_closure_set(v___f_731_, 2, v_e_701_);
lean_closure_set(v___f_731_, 3, v_a_698_);
lean_closure_set(v___f_731_, 4, v_b_723_);
v_d_732_ = lean_expr_instantiate_rev(v_d_722_, v_xs_699_);
lean_dec_ref(v_xs_699_);
lean_dec_ref(v_d_722_);
v___x_733_ = l_Lean_Expr_hasLooseBVars(v_d_732_);
if (v___x_733_ == 0)
{
v___y_709_ = v_n_721_;
v___y_710_ = v_d_732_;
v___y_711_ = v_bi_724_;
v___y_712_ = v___f_731_;
v___y_713_ = v___y_725_;
v___y_714_ = v___y_726_;
v___y_715_ = v___y_727_;
v___y_716_ = v___y_728_;
v___y_717_ = v___y_729_;
goto v___jp_708_;
}
else
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___closed__1);
v___x_735_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v___x_734_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_obj_tag(v___x_735_) == 0)
{
lean_dec_ref_known(v___x_735_, 1);
v___y_709_ = v_n_721_;
v___y_710_ = v_d_732_;
v___y_711_ = v_bi_724_;
v___y_712_ = v___f_731_;
v___y_713_ = v___y_725_;
v___y_714_ = v___y_726_;
v___y_715_ = v___y_727_;
v___y_716_ = v___y_728_;
v___y_717_ = v___y_729_;
goto v___jp_708_;
}
else
{
lean_dec_ref(v_d_732_);
lean_dec_ref(v___f_731_);
lean_dec(v_n_721_);
return v___x_735_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___lam__1(lean_object* v_xs_817_, lean_object* v_a_818_, uint8_t v_isType_819_, lean_object* v_body_820_, lean_object* v_x_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_828_ = lean_array_push(v_xs_817_, v_x_821_);
v___x_829_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_818_, v___x_828_, v_isType_819_, v_body_820_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0___boxed(lean_object* v_a_830_, lean_object* v___x_831_, lean_object* v_f_832_, lean_object* v_args_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
uint8_t v___x_14842__boxed_840_; lean_object* v_res_841_; 
v___x_14842__boxed_840_ = lean_unbox(v___x_831_);
v_res_841_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___lam__0(v_a_830_, v___x_14842__boxed_840_, v_f_832_, v_args_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v_args_833_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders___boxed(lean_object* v_a_842_, lean_object* v_xs_843_, lean_object* v_isType_844_, lean_object* v_e_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
uint8_t v_isType_boxed_852_; lean_object* v_res_853_; 
v_isType_boxed_852_ = lean_unbox(v_isType_844_);
v_res_853_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders(v_a_842_, v_xs_843_, v_isType_boxed_852_, v_e_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec(v_a_846_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit___boxed(lean_object* v_a_854_, lean_object* v_e_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_){
_start:
{
lean_object* v_res_862_; 
v_res_862_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_854_, v_e_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_);
lean_dec(v_a_860_);
lean_dec_ref(v_a_859_);
lean_dec(v_a_858_);
lean_dec_ref(v_a_857_);
lean_dec(v_a_856_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2___boxed(lean_object* v_a_863_, lean_object* v___x_864_, lean_object* v_a_865_, lean_object* v_as_866_, lean_object* v_sz_867_, lean_object* v_i_868_, lean_object* v_b_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
uint8_t v___x_15048__boxed_876_; size_t v_sz_boxed_877_; size_t v_i_boxed_878_; lean_object* v_res_879_; 
v___x_15048__boxed_876_ = lean_unbox(v___x_864_);
v_sz_boxed_877_ = lean_unbox_usize(v_sz_867_);
lean_dec(v_sz_867_);
v_i_boxed_878_ = lean_unbox_usize(v_i_868_);
lean_dec(v_i_868_);
v_res_879_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__2(v_a_863_, v___x_15048__boxed_876_, v_a_865_, v_as_866_, v_sz_boxed_877_, v_i_boxed_878_, v_b_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_870_);
lean_dec_ref(v_as_866_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5(lean_object* v_00_u03b1_880_, lean_object* v_name_881_, uint8_t v_bi_882_, lean_object* v_type_883_, lean_object* v_k_884_, uint8_t v_kind_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___redArg(v_name_881_, v_bi_882_, v_type_883_, v_k_884_, v_kind_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5___boxed(lean_object* v_00_u03b1_893_, lean_object* v_name_894_, lean_object* v_bi_895_, lean_object* v_type_896_, lean_object* v_k_897_, lean_object* v_kind_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_){
_start:
{
uint8_t v_bi_boxed_905_; uint8_t v_kind_boxed_906_; lean_object* v_res_907_; 
v_bi_boxed_905_ = lean_unbox(v_bi_895_);
v_kind_boxed_906_ = lean_unbox(v_kind_898_);
v_res_907_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__5(v_00_u03b1_893_, v_name_894_, v_bi_boxed_905_, v_type_896_, v_k_897_, v_kind_boxed_906_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_);
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
lean_dec(v___y_899_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6(lean_object* v_00_u03b1_908_, lean_object* v_name_909_, lean_object* v_type_910_, lean_object* v_val_911_, lean_object* v_k_912_, uint8_t v_nondep_913_, uint8_t v_kind_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___redArg(v_name_909_, v_type_910_, v_val_911_, v_k_912_, v_nondep_913_, v_kind_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6___boxed(lean_object* v_00_u03b1_922_, lean_object* v_name_923_, lean_object* v_type_924_, lean_object* v_val_925_, lean_object* v_k_926_, lean_object* v_nondep_927_, lean_object* v_kind_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
uint8_t v_nondep_boxed_935_; uint8_t v_kind_boxed_936_; lean_object* v_res_937_; 
v_nondep_boxed_935_ = lean_unbox(v_nondep_927_);
v_kind_boxed_936_ = lean_unbox(v_kind_928_);
v_res_937_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visitBinders_spec__6(v_00_u03b1_922_, v_name_923_, v_type_924_, v_val_925_, v_k_926_, v_nondep_boxed_935_, v_kind_boxed_936_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
lean_dec_ref(v___y_930_);
lean_dec(v___y_929_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0(lean_object* v_00_u03b2_938_, lean_object* v_m_939_, lean_object* v_a_940_, lean_object* v_b_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0___redArg(v_m_939_, v_a_940_, v_b_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1(lean_object* v_00_u03b1_943_, lean_object* v_msg_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v___x_951_; 
v___x_951_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___redArg(v_msg_944_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1___boxed(lean_object* v_00_u03b1_952_, lean_object* v_msg_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1(v_00_u03b1_952_, v_msg_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec(v___y_954_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3(lean_object* v_00_u03b2_961_, lean_object* v_m_962_, lean_object* v_a_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___redArg(v_m_962_, v_a_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3___boxed(lean_object* v_00_u03b2_965_, lean_object* v_m_966_, lean_object* v_a_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3(v_00_u03b2_965_, v_m_966_, v_a_967_);
lean_dec_ref(v_a_967_);
lean_dec_ref(v_m_966_);
return v_res_968_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0(lean_object* v_00_u03b2_969_, lean_object* v_a_970_, lean_object* v_x_971_){
_start:
{
uint8_t v___x_972_; 
v___x_972_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___redArg(v_a_970_, v_x_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_973_, lean_object* v_a_974_, lean_object* v_x_975_){
_start:
{
uint8_t v_res_976_; lean_object* v_r_977_; 
v_res_976_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__0(v_00_u03b2_973_, v_a_974_, v_x_975_);
lean_dec(v_x_975_);
lean_dec_ref(v_a_974_);
v_r_977_ = lean_box(v_res_976_);
return v_r_977_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1(lean_object* v_00_u03b2_978_, lean_object* v_data_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1___redArg(v_data_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2(lean_object* v_00_u03b2_981_, lean_object* v_a_982_, lean_object* v_b_983_, lean_object* v_x_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__2___redArg(v_a_982_, v_b_983_, v_x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7(lean_object* v_00_u03b2_986_, lean_object* v_a_987_, lean_object* v_x_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___redArg(v_a_987_, v_x_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7___boxed(lean_object* v_00_u03b2_990_, lean_object* v_a_991_, lean_object* v_x_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__3_spec__7(v_00_u03b2_990_, v_a_991_, v_x_992_);
lean_dec(v_x_992_);
lean_dec_ref(v_a_991_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_994_, lean_object* v_i_995_, lean_object* v_source_996_, lean_object* v_target_997_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5___redArg(v_i_995_, v_source_996_, v_target_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10(lean_object* v_00_u03b2_999_, lean_object* v_x_1000_, lean_object* v_x_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__0_spec__1_spec__5_spec__10___redArg(v_x_1000_, v_x_1001_);
return v___x_1002_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1003_ = lean_box(0);
v___x_1004_ = lean_unsigned_to_nat(16u);
v___x_1005_ = lean_mk_array(v___x_1004_, v___x_1003_);
return v___x_1005_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1006_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__0);
v___x_1007_ = lean_unsigned_to_nat(0u);
v___x_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v___x_1006_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0(lean_object* v_eAbst_1009_, lean_object* v_a_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1016_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___closed__1);
v___x_1017_ = lean_box(0);
v___x_1018_ = lean_st_mk_ref(v___x_1016_);
v___x_1019_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit(v_a_1010_, v_eAbst_1009_, v___x_1018_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_);
if (lean_obj_tag(v___x_1019_) == 0)
{
lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1027_; 
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_1019_);
if (v_isSharedCheck_1027_ == 0)
{
lean_object* v_unused_1028_; 
v_unused_1028_ = lean_ctor_get(v___x_1019_, 0);
lean_dec(v_unused_1028_);
v___x_1021_ = v___x_1019_;
v_isShared_1022_ = v_isSharedCheck_1027_;
goto v_resetjp_1020_;
}
else
{
lean_dec(v___x_1019_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1027_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1023_; lean_object* v___x_1025_; 
v___x_1023_ = lean_st_ref_get(v___x_1018_);
lean_dec(v___x_1018_);
lean_dec(v___x_1023_);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 0, v___x_1017_);
v___x_1025_ = v___x_1021_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1017_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1036_; 
lean_dec(v___x_1018_);
v_a_1029_ = lean_ctor_get(v___x_1019_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_1019_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1031_ = v___x_1019_;
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1019_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1034_; 
if (v_isShared_1032_ == 0)
{
v___x_1034_ = v___x_1031_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v_a_1029_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
return v___x_1034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___boxed(lean_object* v_eAbst_1037_, lean_object* v_a_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v_res_1044_; 
v_res_1044_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0(v_eAbst_1037_, v_a_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0(lean_object* v_k_1045_, lean_object* v_b_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v___x_1052_; 
lean_inc(v___y_1050_);
lean_inc_ref(v___y_1049_);
lean_inc(v___y_1048_);
lean_inc_ref(v___y_1047_);
v___x_1052_ = lean_apply_6(v_k_1045_, v_b_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, lean_box(0));
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_1053_, lean_object* v_b_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0(v_k_1053_, v_b_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(lean_object* v_name_1061_, uint8_t v_bi_1062_, lean_object* v_type_1063_, lean_object* v_k_1064_, uint8_t v_kind_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___f_1071_; lean_object* v___x_1072_; 
v___f_1071_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1071_, 0, v_k_1064_);
v___x_1072_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1061_, v_bi_1062_, v_type_1063_, v___f_1071_, v_kind_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
if (lean_obj_tag(v___x_1072_) == 0)
{
lean_object* v_a_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
v_a_1073_ = lean_ctor_get(v___x_1072_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1075_ = v___x_1072_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_a_1073_);
lean_dec(v___x_1072_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_a_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
else
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1088_; 
v_a_1081_ = lean_ctor_get(v___x_1072_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1083_ = v___x_1072_;
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1072_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1086_; 
if (v_isShared_1084_ == 0)
{
v___x_1086_ = v___x_1083_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_a_1081_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_name_1089_, lean_object* v_bi_1090_, lean_object* v_type_1091_, lean_object* v_k_1092_, lean_object* v_kind_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
uint8_t v_bi_boxed_1099_; uint8_t v_kind_boxed_1100_; lean_object* v_res_1101_; 
v_bi_boxed_1099_ = lean_unbox(v_bi_1090_);
v_kind_boxed_1100_ = lean_unbox(v_kind_1093_);
v_res_1101_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(v_name_1089_, v_bi_boxed_1099_, v_type_1091_, v_k_1092_, v_kind_boxed_1100_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(lean_object* v_name_1102_, lean_object* v_type_1103_, lean_object* v_k_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
uint8_t v___x_1110_; uint8_t v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = 0;
v___x_1111_ = 0;
v___x_1112_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(v_name_1102_, v___x_1110_, v_type_1103_, v_k_1104_, v___x_1111_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg___boxed(lean_object* v_name_1113_, lean_object* v_type_1114_, lean_object* v_k_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v_name_1113_, v_type_1114_, v_k_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(lean_object* v_00_u03b1_1125_, lean_object* v_eAbst_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v___f_1132_; lean_object* v___x_1133_; 
v___f_1132_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1132_, 0, v_eAbst_1126_);
v___x_1133_ = l_Lean_Meta_saveState___redArg(v_a_1128_, v_a_1130_);
if (lean_obj_tag(v___x_1133_) == 0)
{
lean_object* v_a_1134_; lean_object* v___y_1136_; lean_object* v___x_1178_; uint8_t v_transparency_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v_a_1134_ = lean_ctor_get(v___x_1133_, 0);
lean_inc(v_a_1134_);
lean_dec_ref_known(v___x_1133_, 1);
v___x_1178_ = l_Lean_Meta_Context_config(v_a_1127_);
v_transparency_1179_ = lean_ctor_get_uint8(v___x_1178_, 9);
lean_dec_ref(v___x_1178_);
v___x_1180_ = 0;
v___x_1181_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1));
v___x_1182_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1179_, v___x_1180_);
if (v___x_1182_ == 0)
{
lean_object* v_keyedConfig_1183_; uint8_t v_trackZetaDelta_1184_; lean_object* v_zetaDeltaSet_1185_; lean_object* v_lctx_1186_; lean_object* v_localInstances_1187_; lean_object* v_defEqCtx_x3f_1188_; lean_object* v_synthPendingDepth_1189_; lean_object* v_customCanUnfoldPredicate_x3f_1190_; uint8_t v_univApprox_1191_; uint8_t v_inTypeClassResolution_1192_; uint8_t v_cacheInferType_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v_keyedConfig_1183_ = lean_ctor_get(v_a_1127_, 0);
v_trackZetaDelta_1184_ = lean_ctor_get_uint8(v_a_1127_, sizeof(void*)*7);
v_zetaDeltaSet_1185_ = lean_ctor_get(v_a_1127_, 1);
v_lctx_1186_ = lean_ctor_get(v_a_1127_, 2);
v_localInstances_1187_ = lean_ctor_get(v_a_1127_, 3);
v_defEqCtx_x3f_1188_ = lean_ctor_get(v_a_1127_, 4);
v_synthPendingDepth_1189_ = lean_ctor_get(v_a_1127_, 5);
v_customCanUnfoldPredicate_x3f_1190_ = lean_ctor_get(v_a_1127_, 6);
v_univApprox_1191_ = lean_ctor_get_uint8(v_a_1127_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1192_ = lean_ctor_get_uint8(v_a_1127_, sizeof(void*)*7 + 2);
v_cacheInferType_1193_ = lean_ctor_get_uint8(v_a_1127_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1183_);
v___x_1194_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1180_, v_keyedConfig_1183_);
lean_inc(v_customCanUnfoldPredicate_x3f_1190_);
lean_inc(v_synthPendingDepth_1189_);
lean_inc(v_defEqCtx_x3f_1188_);
lean_inc_ref(v_localInstances_1187_);
lean_inc_ref(v_lctx_1186_);
lean_inc(v_zetaDeltaSet_1185_);
v___x_1195_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v_zetaDeltaSet_1185_);
lean_ctor_set(v___x_1195_, 2, v_lctx_1186_);
lean_ctor_set(v___x_1195_, 3, v_localInstances_1187_);
lean_ctor_set(v___x_1195_, 4, v_defEqCtx_x3f_1188_);
lean_ctor_set(v___x_1195_, 5, v_synthPendingDepth_1189_);
lean_ctor_set(v___x_1195_, 6, v_customCanUnfoldPredicate_x3f_1190_);
lean_ctor_set_uint8(v___x_1195_, sizeof(void*)*7, v_trackZetaDelta_1184_);
lean_ctor_set_uint8(v___x_1195_, sizeof(void*)*7 + 1, v_univApprox_1191_);
lean_ctor_set_uint8(v___x_1195_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1192_);
lean_ctor_set_uint8(v___x_1195_, sizeof(void*)*7 + 3, v_cacheInferType_1193_);
v___x_1196_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v___x_1181_, v_00_u03b1_1125_, v___f_1132_, v___x_1195_, v_a_1128_, v_a_1129_, v_a_1130_);
lean_dec_ref_known(v___x_1195_, 7);
v___y_1136_ = v___x_1196_;
goto v___jp_1135_;
}
else
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v___x_1181_, v_00_u03b1_1125_, v___f_1132_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_);
v___y_1136_ = v___x_1197_;
goto v___jp_1135_;
}
v___jp_1135_:
{
if (lean_obj_tag(v___y_1136_) == 0)
{
lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1145_; 
lean_dec(v_a_1134_);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___y_1136_);
if (v_isSharedCheck_1145_ == 0)
{
lean_object* v_unused_1146_; 
v_unused_1146_ = lean_ctor_get(v___y_1136_, 0);
lean_dec(v_unused_1146_);
v___x_1138_ = v___y_1136_;
v_isShared_1139_ = v_isSharedCheck_1145_;
goto v_resetjp_1137_;
}
else
{
lean_dec(v___y_1136_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1145_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1143_; 
v___x_1140_ = 1;
v___x_1141_ = lean_box(v___x_1140_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v___x_1141_);
v___x_1143_ = v___x_1138_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1141_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
else
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1177_; 
v_a_1147_ = lean_ctor_get(v___y_1136_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v___y_1136_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1149_ = v___y_1136_;
v_isShared_1150_ = v_isSharedCheck_1177_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v___y_1136_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1177_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
uint8_t v___x_1151_; 
v___x_1151_ = l_Lean_Exception_isInterrupt(v_a_1147_);
if (v___x_1151_ == 0)
{
uint8_t v___x_1152_; 
lean_inc(v_a_1147_);
v___x_1152_ = l_Lean_Exception_isRuntime(v_a_1147_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
lean_del_object(v___x_1149_);
lean_dec(v_a_1147_);
v___x_1153_ = l_Lean_Meta_SavedState_restore___redArg(v_a_1134_, v_a_1128_, v_a_1130_);
if (lean_obj_tag(v___x_1153_) == 0)
{
lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1161_; 
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1153_);
if (v_isSharedCheck_1161_ == 0)
{
lean_object* v_unused_1162_; 
v_unused_1162_ = lean_ctor_get(v___x_1153_, 0);
lean_dec(v_unused_1162_);
v___x_1155_ = v___x_1153_;
v_isShared_1156_ = v_isSharedCheck_1161_;
goto v_resetjp_1154_;
}
else
{
lean_dec(v___x_1153_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1161_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1157_; lean_object* v___x_1159_; 
v___x_1157_ = lean_box(v___x_1152_);
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 0, v___x_1157_);
v___x_1159_ = v___x_1155_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v___x_1157_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
else
{
lean_object* v_a_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1170_; 
v_a_1163_ = lean_ctor_get(v___x_1153_, 0);
v_isSharedCheck_1170_ = !lean_is_exclusive(v___x_1153_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1165_ = v___x_1153_;
v_isShared_1166_ = v_isSharedCheck_1170_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_a_1163_);
lean_dec(v___x_1153_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1170_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1168_; 
if (v_isShared_1166_ == 0)
{
v___x_1168_ = v___x_1165_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_a_1163_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
return v___x_1168_;
}
}
}
}
else
{
lean_object* v___x_1172_; 
lean_dec(v_a_1134_);
if (v_isShared_1150_ == 0)
{
v___x_1172_ = v___x_1149_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v_a_1147_);
v___x_1172_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
return v___x_1172_;
}
}
}
else
{
lean_object* v___x_1175_; 
lean_dec(v_a_1134_);
if (v_isShared_1150_ == 0)
{
v___x_1175_ = v___x_1149_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_a_1147_);
v___x_1175_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
return v___x_1175_;
}
}
}
}
}
}
else
{
lean_object* v_a_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1205_; 
lean_dec_ref(v___f_1132_);
lean_dec_ref(v_00_u03b1_1125_);
v_a_1198_ = lean_ctor_get(v___x_1133_, 0);
v_isSharedCheck_1205_ = !lean_is_exclusive(v___x_1133_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1200_ = v___x_1133_;
v_isShared_1201_ = v_isSharedCheck_1205_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_a_1198_);
lean_dec(v___x_1133_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1205_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1203_; 
if (v_isShared_1201_ == 0)
{
v___x_1203_ = v___x_1200_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_a_1198_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___boxed(lean_object* v_00_u03b1_1206_, lean_object* v_eAbst_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v_res_1213_; 
v_res_1213_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(v_00_u03b1_1206_, v_eAbst_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
return v_res_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0(lean_object* v_00_u03b1_1214_, lean_object* v_name_1215_, uint8_t v_bi_1216_, lean_object* v_type_1217_, lean_object* v_k_1218_, uint8_t v_kind_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___redArg(v_name_1215_, v_bi_1216_, v_type_1217_, v_k_1218_, v_kind_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1226_, lean_object* v_name_1227_, lean_object* v_bi_1228_, lean_object* v_type_1229_, lean_object* v_k_1230_, lean_object* v_kind_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
uint8_t v_bi_boxed_1237_; uint8_t v_kind_boxed_1238_; lean_object* v_res_1239_; 
v_bi_boxed_1237_ = lean_unbox(v_bi_1228_);
v_kind_boxed_1238_ = lean_unbox(v_kind_1231_);
v_res_1239_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0_spec__0(v_00_u03b1_1226_, v_name_1227_, v_bi_boxed_1237_, v_type_1229_, v_k_1230_, v_kind_boxed_1238_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0(lean_object* v_00_u03b1_1240_, lean_object* v_name_1241_, lean_object* v_type_1242_, lean_object* v_k_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v_name_1241_, v_type_1242_, v_k_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___boxed(lean_object* v_00_u03b1_1250_, lean_object* v_name_1251_, lean_object* v_type_1252_, lean_object* v_k_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0(v_00_u03b1_1250_, v_name_1251_, v_type_1252_, v_k_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_);
lean_dec(v___y_1257_);
lean_dec_ref(v___y_1256_);
lean_dec(v___y_1255_);
lean_dec_ref(v___y_1254_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(lean_object* v_e_1260_, lean_object* v___y_1261_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = l_Lean_Expr_hasMVar(v_e_1260_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1264_; 
v___x_1264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1264_, 0, v_e_1260_);
return v___x_1264_;
}
else
{
lean_object* v___x_1265_; lean_object* v_mctx_1266_; lean_object* v___x_1267_; lean_object* v_fst_1268_; lean_object* v_snd_1269_; lean_object* v___x_1270_; lean_object* v_cache_1271_; lean_object* v_zetaDeltaFVarIds_1272_; lean_object* v_postponed_1273_; lean_object* v_diag_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1283_; 
v___x_1265_ = lean_st_ref_get(v___y_1261_);
v_mctx_1266_ = lean_ctor_get(v___x_1265_, 0);
lean_inc_ref(v_mctx_1266_);
lean_dec(v___x_1265_);
v___x_1267_ = l_Lean_instantiateMVarsCore(v_mctx_1266_, v_e_1260_);
v_fst_1268_ = lean_ctor_get(v___x_1267_, 0);
lean_inc(v_fst_1268_);
v_snd_1269_ = lean_ctor_get(v___x_1267_, 1);
lean_inc(v_snd_1269_);
lean_dec_ref(v___x_1267_);
v___x_1270_ = lean_st_ref_take(v___y_1261_);
v_cache_1271_ = lean_ctor_get(v___x_1270_, 1);
v_zetaDeltaFVarIds_1272_ = lean_ctor_get(v___x_1270_, 2);
v_postponed_1273_ = lean_ctor_get(v___x_1270_, 3);
v_diag_1274_ = lean_ctor_get(v___x_1270_, 4);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1270_);
if (v_isSharedCheck_1283_ == 0)
{
lean_object* v_unused_1284_; 
v_unused_1284_ = lean_ctor_get(v___x_1270_, 0);
lean_dec(v_unused_1284_);
v___x_1276_ = v___x_1270_;
v_isShared_1277_ = v_isSharedCheck_1283_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_diag_1274_);
lean_inc(v_postponed_1273_);
lean_inc(v_zetaDeltaFVarIds_1272_);
lean_inc(v_cache_1271_);
lean_dec(v___x_1270_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1283_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1279_; 
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 0, v_snd_1269_);
v___x_1279_ = v___x_1276_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_snd_1269_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v_cache_1271_);
lean_ctor_set(v_reuseFailAlloc_1282_, 2, v_zetaDeltaFVarIds_1272_);
lean_ctor_set(v_reuseFailAlloc_1282_, 3, v_postponed_1273_);
lean_ctor_set(v_reuseFailAlloc_1282_, 4, v_diag_1274_);
v___x_1279_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1280_ = lean_st_ref_put(v___y_1261_, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1281_, 0, v_fst_1268_);
return v___x_1281_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg___boxed(lean_object* v_e_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_e_1285_, v___y_1286_);
lean_dec(v___y_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1(lean_object* v_e_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
lean_object* v___x_1295_; 
v___x_1295_ = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_e_1289_, v___y_1291_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___boxed(lean_object* v_e_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1(v_e_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
return v_res_1302_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(lean_object* v_opts_1303_, lean_object* v_opt_1304_){
_start:
{
lean_object* v_name_1305_; lean_object* v_defValue_1306_; lean_object* v_map_1307_; lean_object* v___x_1308_; 
v_name_1305_ = lean_ctor_get(v_opt_1304_, 0);
v_defValue_1306_ = lean_ctor_get(v_opt_1304_, 1);
v_map_1307_ = lean_ctor_get(v_opts_1303_, 0);
v___x_1308_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1307_, v_name_1305_);
if (lean_obj_tag(v___x_1308_) == 0)
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_unbox(v_defValue_1306_);
return v___x_1309_;
}
else
{
lean_object* v_val_1310_; 
v_val_1310_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_val_1310_);
lean_dec_ref_known(v___x_1308_, 1);
if (lean_obj_tag(v_val_1310_) == 1)
{
uint8_t v_v_1311_; 
v_v_1311_ = lean_ctor_get_uint8(v_val_1310_, 0);
lean_dec_ref_known(v_val_1310_, 0);
return v_v_1311_;
}
else
{
uint8_t v___x_1312_; 
lean_dec(v_val_1310_);
v___x_1312_ = lean_unbox(v_defValue_1306_);
return v___x_1312_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7___boxed(lean_object* v_opts_1313_, lean_object* v_opt_1314_){
_start:
{
uint8_t v_res_1315_; lean_object* v_r_1316_; 
v_res_1315_ = l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(v_opts_1313_, v_opt_1314_);
lean_dec_ref(v_opt_1314_);
lean_dec_ref(v_opts_1313_);
v_r_1316_ = lean_box(v_res_1315_);
return v_r_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(lean_object* v_mvarId_1317_, lean_object* v_x_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1317_, v_x_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
if (lean_obj_tag(v___x_1324_) == 0)
{
lean_object* v_a_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1332_; 
v_a_1325_ = lean_ctor_get(v___x_1324_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1324_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1327_ = v___x_1324_;
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_a_1325_);
lean_dec(v___x_1324_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1330_; 
if (v_isShared_1328_ == 0)
{
v___x_1330_ = v___x_1327_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_a_1325_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
return v___x_1330_;
}
}
}
else
{
lean_object* v_a_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1340_; 
v_a_1333_ = lean_ctor_get(v___x_1324_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v___x_1324_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1335_ = v___x_1324_;
v_isShared_1336_ = v_isSharedCheck_1340_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_a_1333_);
lean_dec(v___x_1324_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1340_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___x_1338_; 
if (v_isShared_1336_ == 0)
{
v___x_1338_ = v___x_1335_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v_a_1333_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg___boxed(lean_object* v_mvarId_1341_, lean_object* v_x_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(v_mvarId_1341_, v_x_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
lean_dec(v___y_1346_);
lean_dec_ref(v___y_1345_);
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8(lean_object* v_00_u03b1_1349_, lean_object* v_mvarId_1350_, lean_object* v_x_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
lean_object* v___x_1357_; 
v___x_1357_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(v_mvarId_1350_, v_x_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
return v___x_1357_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___boxed(lean_object* v_00_u03b1_1358_, lean_object* v_mvarId_1359_, lean_object* v_x_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
v_res_1366_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8(v_00_u03b1_1358_, v_mvarId_1359_, v_x_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__0(lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1375_ = lean_expr_instantiate1(v_a_1367_, v_a_1369_);
v___x_1376_ = lean_infer_type(v___x_1375_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
if (lean_obj_tag(v___x_1376_) == 0)
{
lean_object* v_a_1377_; lean_object* v___x_1378_; 
v_a_1377_ = lean_ctor_get(v___x_1376_, 0);
lean_inc(v_a_1377_);
lean_dec_ref_known(v___x_1376_, 1);
v___x_1378_ = l_Lean_Meta_isExprDefEq(v_a_1377_, v_a_1368_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
return v___x_1378_;
}
else
{
lean_object* v_a_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1386_; 
lean_dec_ref(v_a_1368_);
v_a_1379_ = lean_ctor_get(v___x_1376_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1376_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1381_ = v___x_1376_;
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_a_1379_);
lean_dec(v___x_1376_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v___x_1384_; 
if (v_isShared_1382_ == 0)
{
v___x_1384_ = v___x_1381_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v_a_1379_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__0___boxed(lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v_res_1395_; 
v_res_1395_ = l_Lean_MVarId_rewrite___lam__0(v_a_1387_, v_a_1388_, v_a_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec_ref(v_a_1389_);
lean_dec_ref(v_a_1387_);
return v_res_1395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(size_t v_sz_1396_, size_t v_i_1397_, lean_object* v_bs_1398_){
_start:
{
uint8_t v___x_1399_; 
v___x_1399_ = lean_usize_dec_lt(v_i_1397_, v_sz_1396_);
if (v___x_1399_ == 0)
{
return v_bs_1398_;
}
else
{
lean_object* v_v_1400_; lean_object* v___x_1401_; lean_object* v_bs_x27_1402_; lean_object* v___x_1403_; size_t v___x_1404_; size_t v___x_1405_; lean_object* v___x_1406_; 
v_v_1400_ = lean_array_uget(v_bs_1398_, v_i_1397_);
v___x_1401_ = lean_unsigned_to_nat(0u);
v_bs_x27_1402_ = lean_array_uset(v_bs_1398_, v_i_1397_, v___x_1401_);
v___x_1403_ = l_Lean_Expr_mvarId_x21(v_v_1400_);
lean_dec(v_v_1400_);
v___x_1404_ = ((size_t)1ULL);
v___x_1405_ = lean_usize_add(v_i_1397_, v___x_1404_);
v___x_1406_ = lean_array_uset(v_bs_x27_1402_, v_i_1397_, v___x_1403_);
v_i_1397_ = v___x_1405_;
v_bs_1398_ = v___x_1406_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3___boxed(lean_object* v_sz_1408_, lean_object* v_i_1409_, lean_object* v_bs_1410_){
_start:
{
size_t v_sz_boxed_1411_; size_t v_i_boxed_1412_; lean_object* v_res_1413_; 
v_sz_boxed_1411_ = lean_unbox_usize(v_sz_1408_);
lean_dec(v_sz_1408_);
v_i_boxed_1412_ = lean_unbox_usize(v_i_1409_);
lean_dec(v_i_1409_);
v_res_1413_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(v_sz_boxed_1411_, v_i_boxed_1412_, v_bs_1410_);
return v_res_1413_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(lean_object* v_keys_1414_, lean_object* v_i_1415_, lean_object* v_k_1416_){
_start:
{
lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___x_1417_ = lean_array_get_size(v_keys_1414_);
v___x_1418_ = lean_nat_dec_lt(v_i_1415_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_dec(v_i_1415_);
return v___x_1418_;
}
else
{
lean_object* v_k_x27_1419_; uint8_t v___x_1420_; 
v_k_x27_1419_ = lean_array_fget_borrowed(v_keys_1414_, v_i_1415_);
v___x_1420_ = l_Lean_instBEqMVarId_beq(v_k_1416_, v_k_x27_1419_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = lean_unsigned_to_nat(1u);
v___x_1422_ = lean_nat_add(v_i_1415_, v___x_1421_);
lean_dec(v_i_1415_);
v_i_1415_ = v___x_1422_;
goto _start;
}
else
{
lean_dec(v_i_1415_);
return v___x_1418_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg___boxed(lean_object* v_keys_1424_, lean_object* v_i_1425_, lean_object* v_k_1426_){
_start:
{
uint8_t v_res_1427_; lean_object* v_r_1428_; 
v_res_1427_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(v_keys_1424_, v_i_1425_, v_k_1426_);
lean_dec(v_k_1426_);
lean_dec_ref(v_keys_1424_);
v_r_1428_ = lean_box(v_res_1427_);
return v_r_1428_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(lean_object* v_x_1429_, size_t v_x_1430_, lean_object* v_x_1431_){
_start:
{
if (lean_obj_tag(v_x_1429_) == 0)
{
lean_object* v_es_1432_; lean_object* v___x_1433_; size_t v___x_1434_; size_t v___x_1435_; lean_object* v_j_1436_; lean_object* v___x_1437_; 
v_es_1432_ = lean_ctor_get(v_x_1429_, 0);
v___x_1433_ = lean_box(2);
v___x_1434_ = ((size_t)31ULL);
v___x_1435_ = lean_usize_land(v_x_1430_, v___x_1434_);
v_j_1436_ = lean_usize_to_nat(v___x_1435_);
v___x_1437_ = lean_array_get_borrowed(v___x_1433_, v_es_1432_, v_j_1436_);
lean_dec(v_j_1436_);
switch(lean_obj_tag(v___x_1437_))
{
case 0:
{
lean_object* v_key_1438_; uint8_t v___x_1439_; 
v_key_1438_ = lean_ctor_get(v___x_1437_, 0);
v___x_1439_ = l_Lean_instBEqMVarId_beq(v_x_1431_, v_key_1438_);
return v___x_1439_;
}
case 1:
{
lean_object* v_node_1440_; size_t v___x_1441_; size_t v___x_1442_; 
v_node_1440_ = lean_ctor_get(v___x_1437_, 0);
v___x_1441_ = ((size_t)5ULL);
v___x_1442_ = lean_usize_shift_right(v_x_1430_, v___x_1441_);
v_x_1429_ = v_node_1440_;
v_x_1430_ = v___x_1442_;
goto _start;
}
default: 
{
uint8_t v___x_1444_; 
v___x_1444_ = 0;
return v___x_1444_;
}
}
}
else
{
lean_object* v_ks_1445_; lean_object* v___x_1446_; uint8_t v___x_1447_; 
v_ks_1445_ = lean_ctor_get(v_x_1429_, 0);
v___x_1446_ = lean_unsigned_to_nat(0u);
v___x_1447_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(v_ks_1445_, v___x_1446_, v_x_1431_);
return v___x_1447_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_1448_, lean_object* v_x_1449_, lean_object* v_x_1450_){
_start:
{
size_t v_x_17953__boxed_1451_; uint8_t v_res_1452_; lean_object* v_r_1453_; 
v_x_17953__boxed_1451_ = lean_unbox_usize(v_x_1449_);
lean_dec(v_x_1449_);
v_res_1452_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(v_x_1448_, v_x_17953__boxed_1451_, v_x_1450_);
lean_dec(v_x_1450_);
lean_dec_ref(v_x_1448_);
v_r_1453_ = lean_box(v_res_1452_);
return v_r_1453_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(lean_object* v_x_1454_, lean_object* v_x_1455_){
_start:
{
uint64_t v___x_1456_; size_t v___x_1457_; uint8_t v___x_1458_; 
v___x_1456_ = l_Lean_instHashableMVarId_hash(v_x_1455_);
v___x_1457_ = lean_uint64_to_usize(v___x_1456_);
v___x_1458_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(v_x_1454_, v___x_1457_, v_x_1455_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg___boxed(lean_object* v_x_1459_, lean_object* v_x_1460_){
_start:
{
uint8_t v_res_1461_; lean_object* v_r_1462_; 
v_res_1461_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(v_x_1459_, v_x_1460_);
lean_dec(v_x_1460_);
lean_dec_ref(v_x_1459_);
v_r_1462_ = lean_box(v_res_1461_);
return v_r_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(lean_object* v_mvarId_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v___x_1466_; lean_object* v_mctx_1467_; lean_object* v_eAssignment_1468_; uint8_t v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1466_ = lean_st_ref_get(v___y_1464_);
v_mctx_1467_ = lean_ctor_get(v___x_1466_, 0);
lean_inc_ref(v_mctx_1467_);
lean_dec(v___x_1466_);
v_eAssignment_1468_ = lean_ctor_get(v_mctx_1467_, 8);
lean_inc_ref(v_eAssignment_1468_);
lean_dec_ref(v_mctx_1467_);
v___x_1469_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(v_eAssignment_1468_, v_mvarId_1463_);
lean_dec_ref(v_eAssignment_1468_);
v___x_1470_ = lean_box(v___x_1469_);
v___x_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg___boxed(lean_object* v_mvarId_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(v_mvarId_1472_, v___y_1473_);
lean_dec(v___y_1473_);
lean_dec(v_mvarId_1472_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(lean_object* v_as_1476_, size_t v_i_1477_, size_t v_stop_1478_, lean_object* v_b_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v_a_1486_; uint8_t v___x_1490_; 
v___x_1490_ = lean_usize_dec_eq(v_i_1477_, v_stop_1478_);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; lean_object* v___x_1492_; 
v___x_1491_ = lean_array_uget_borrowed(v_as_1476_, v_i_1477_);
v___x_1492_ = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(v___x_1491_, v___y_1481_);
if (lean_obj_tag(v___x_1492_) == 0)
{
lean_object* v_a_1493_; uint8_t v___x_1494_; 
v_a_1493_ = lean_ctor_get(v___x_1492_, 0);
lean_inc(v_a_1493_);
lean_dec_ref_known(v___x_1492_, 1);
v___x_1494_ = lean_unbox(v_a_1493_);
lean_dec(v_a_1493_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; 
lean_inc(v___x_1491_);
v___x_1495_ = lean_array_push(v_b_1479_, v___x_1491_);
v_a_1486_ = v___x_1495_;
goto v___jp_1485_;
}
else
{
v_a_1486_ = v_b_1479_;
goto v___jp_1485_;
}
}
else
{
lean_object* v_a_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1503_; 
lean_dec_ref(v_b_1479_);
v_a_1496_ = lean_ctor_get(v___x_1492_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1492_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1498_ = v___x_1492_;
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_a_1496_);
lean_dec(v___x_1492_);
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
else
{
lean_object* v___x_1504_; 
v___x_1504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1504_, 0, v_b_1479_);
return v___x_1504_;
}
v___jp_1485_:
{
size_t v___x_1487_; size_t v___x_1488_; 
v___x_1487_ = ((size_t)1ULL);
v___x_1488_ = lean_usize_add(v_i_1477_, v___x_1487_);
v_i_1477_ = v___x_1488_;
v_b_1479_ = v_a_1486_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6___boxed(lean_object* v_as_1505_, lean_object* v_i_1506_, lean_object* v_stop_1507_, lean_object* v_b_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
size_t v_i_boxed_1514_; size_t v_stop_boxed_1515_; lean_object* v_res_1516_; 
v_i_boxed_1514_ = lean_unbox_usize(v_i_1506_);
lean_dec(v_i_1506_);
v_stop_boxed_1515_ = lean_unbox_usize(v_stop_1507_);
lean_dec(v_stop_1507_);
v_res_1516_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(v_as_1505_, v_i_boxed_1514_, v_stop_boxed_1515_, v_b_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
lean_dec_ref(v_as_1505_);
return v_res_1516_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(lean_object* v_a_1517_, lean_object* v_as_1518_, size_t v_i_1519_, size_t v_stop_1520_){
_start:
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_usize_dec_eq(v_i_1519_, v_stop_1520_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; uint8_t v___x_1523_; 
v___x_1522_ = lean_array_uget_borrowed(v_as_1518_, v_i_1519_);
v___x_1523_ = l_Lean_instBEqMVarId_beq(v_a_1517_, v___x_1522_);
if (v___x_1523_ == 0)
{
size_t v___x_1524_; size_t v___x_1525_; 
v___x_1524_ = ((size_t)1ULL);
v___x_1525_ = lean_usize_add(v_i_1519_, v___x_1524_);
v_i_1519_ = v___x_1525_;
goto _start;
}
else
{
return v___x_1523_;
}
}
else
{
uint8_t v___x_1527_; 
v___x_1527_ = 0;
return v___x_1527_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5___boxed(lean_object* v_a_1528_, lean_object* v_as_1529_, lean_object* v_i_1530_, lean_object* v_stop_1531_){
_start:
{
size_t v_i_boxed_1532_; size_t v_stop_boxed_1533_; uint8_t v_res_1534_; lean_object* v_r_1535_; 
v_i_boxed_1532_ = lean_unbox_usize(v_i_1530_);
lean_dec(v_i_1530_);
v_stop_boxed_1533_ = lean_unbox_usize(v_stop_1531_);
lean_dec(v_stop_1531_);
v_res_1534_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(v_a_1528_, v_as_1529_, v_i_boxed_1532_, v_stop_boxed_1533_);
lean_dec_ref(v_as_1529_);
lean_dec(v_a_1528_);
v_r_1535_ = lean_box(v_res_1534_);
return v_r_1535_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(lean_object* v_as_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1538_ = lean_unsigned_to_nat(0u);
v___x_1539_ = lean_array_get_size(v_as_1536_);
v___x_1540_ = lean_nat_dec_lt(v___x_1538_, v___x_1539_);
if (v___x_1540_ == 0)
{
return v___x_1540_;
}
else
{
size_t v___x_1541_; size_t v___x_1542_; uint8_t v___x_1543_; 
v___x_1541_ = ((size_t)0ULL);
v___x_1542_ = lean_usize_of_nat(v___x_1539_);
v___x_1543_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_MVarId_rewrite_spec__4_spec__5(v_a_1537_, v_as_1536_, v___x_1541_, v___x_1542_);
return v___x_1543_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_MVarId_rewrite_spec__4___boxed(lean_object* v_as_1544_, lean_object* v_a_1545_){
_start:
{
uint8_t v_res_1546_; lean_object* v_r_1547_; 
v_res_1546_ = l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(v_as_1544_, v_a_1545_);
lean_dec(v_a_1545_);
lean_dec_ref(v_as_1544_);
v_r_1547_ = lean_box(v_res_1546_);
return v_r_1547_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(lean_object* v_a_1548_, lean_object* v_as_1549_, size_t v_i_1550_, size_t v_stop_1551_, lean_object* v_b_1552_){
_start:
{
lean_object* v___y_1554_; uint8_t v___x_1558_; 
v___x_1558_ = lean_usize_dec_eq(v_i_1550_, v_stop_1551_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; uint8_t v___x_1560_; 
v___x_1559_ = lean_array_uget_borrowed(v_as_1549_, v_i_1550_);
v___x_1560_ = l_Array_contains___at___00Lean_MVarId_rewrite_spec__4(v_a_1548_, v___x_1559_);
if (v___x_1560_ == 0)
{
lean_object* v___x_1561_; 
lean_inc(v___x_1559_);
v___x_1561_ = lean_array_push(v_b_1552_, v___x_1559_);
v___y_1554_ = v___x_1561_;
goto v___jp_1553_;
}
else
{
v___y_1554_ = v_b_1552_;
goto v___jp_1553_;
}
}
else
{
return v_b_1552_;
}
v___jp_1553_:
{
size_t v___x_1555_; size_t v___x_1556_; 
v___x_1555_ = ((size_t)1ULL);
v___x_1556_ = lean_usize_add(v_i_1550_, v___x_1555_);
v_i_1550_ = v___x_1556_;
v_b_1552_ = v___y_1554_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5___boxed(lean_object* v_a_1562_, lean_object* v_as_1563_, lean_object* v_i_1564_, lean_object* v_stop_1565_, lean_object* v_b_1566_){
_start:
{
size_t v_i_boxed_1567_; size_t v_stop_boxed_1568_; lean_object* v_res_1569_; 
v_i_boxed_1567_ = lean_unbox_usize(v_i_1564_);
lean_dec(v_i_1564_);
v_stop_boxed_1568_ = lean_unbox_usize(v_stop_1565_);
lean_dec(v_stop_1565_);
v_res_1569_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(v_a_1562_, v_as_1563_, v_i_boxed_1567_, v_stop_boxed_1568_, v_b_1566_);
lean_dec_ref(v_as_1563_);
lean_dec_ref(v_a_1562_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(lean_object* v_msg_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v_ref_1576_; lean_object* v___x_1577_; lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1586_; 
v_ref_1576_ = lean_ctor_get(v___y_1573_, 2);
v___x_1577_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_visit_spec__1_spec__4(v_msg_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_);
v_a_1578_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1580_ = v___x_1577_;
v_isShared_1581_ = v_isSharedCheck_1586_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1577_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1586_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1584_; 
lean_inc(v_ref_1576_);
v___x_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1582_, 0, v_ref_1576_);
lean_ctor_set(v___x_1582_, 1, v_a_1578_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set_tag(v___x_1580_, 1);
lean_ctor_set(v___x_1580_, 0, v___x_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v___x_1582_);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg___boxed(lean_object* v_msg_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_){
_start:
{
lean_object* v_res_1593_; 
v_res_1593_ = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v_msg_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
return v_res_1593_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__0));
v___x_1596_ = l_Lean_stringToMessageData(v___x_1595_);
return v___x_1596_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__2));
v___x_1599_ = l_Lean_stringToMessageData(v___x_1598_);
return v___x_1599_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__8(void){
_start:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1606_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__7));
v___x_1607_ = l_Lean_stringToMessageData(v___x_1606_);
return v___x_1607_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__10(void){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1609_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__9));
v___x_1610_ = l_Lean_stringToMessageData(v___x_1609_);
return v___x_1610_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__12(void){
_start:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1612_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__11));
v___x_1613_ = l_Lean_stringToMessageData(v___x_1612_);
return v___x_1613_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__14(void){
_start:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1615_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__13));
v___x_1616_ = l_Lean_stringToMessageData(v___x_1615_);
return v___x_1616_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__16(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__15));
v___x_1619_ = l_Lean_stringToMessageData(v___x_1618_);
return v___x_1619_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__18(void){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1621_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__17));
v___x_1622_ = l_Lean_stringToMessageData(v___x_1621_);
return v___x_1622_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__20(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__19));
v___x_1625_ = l_Lean_stringToMessageData(v___x_1624_);
return v___x_1625_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__25(void){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__24));
v___x_1633_ = l_Lean_stringToMessageData(v___x_1632_);
return v___x_1633_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__29(void){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1638_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__28));
v___x_1639_ = l_Lean_stringToMessageData(v___x_1638_);
return v___x_1639_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__31(void){
_start:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__30));
v___x_1642_ = l_Lean_stringToMessageData(v___x_1641_);
return v___x_1642_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__33(void){
_start:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1644_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__32));
v___x_1645_ = l_Lean_stringToMessageData(v___x_1644_);
return v___x_1645_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__35(void){
_start:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1647_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__34));
v___x_1648_ = l_Lean_stringToMessageData(v___x_1647_);
return v___x_1648_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__37(void){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1650_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__36));
v___x_1651_ = l_Lean_stringToMessageData(v___x_1650_);
return v___x_1651_;
}
}
static lean_object* _init_l_Lean_MVarId_rewrite___lam__1___closed__44(void){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1660_ = lean_box(0);
v___x_1661_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__43));
v___x_1662_ = l_Lean_mkConst(v___x_1661_, v___x_1660_);
return v___x_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__1(lean_object* v_mvarId_1663_, lean_object* v___x_1664_, lean_object* v_heq_1665_, lean_object* v_e_1666_, lean_object* v_config_1667_, uint8_t v_symm_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v___y_1697_; lean_object* v___x_1702_; 
lean_inc(v___x_1664_);
lean_inc(v_mvarId_1663_);
v___x_1702_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_1663_, v___x_1664_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
if (lean_obj_tag(v___x_1702_) == 0)
{
lean_object* v___x_1703_; 
lean_dec_ref_known(v___x_1702_, 1);
lean_inc_ref(v_heq_1665_);
v___x_1703_ = lean_infer_type(v_heq_1665_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
if (lean_obj_tag(v___x_1703_) == 0)
{
lean_object* v_a_1704_; lean_object* v___x_1705_; lean_object* v_a_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_2238_; 
v_a_1704_ = lean_ctor_get(v___x_1703_, 0);
lean_inc(v_a_1704_);
lean_dec_ref_known(v___x_1703_, 1);
v___x_1705_ = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_a_1704_, v___y_1670_);
v_a_1706_ = lean_ctor_get(v___x_1705_, 0);
v_isSharedCheck_2238_ = !lean_is_exclusive(v___x_1705_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_1708_ = v___x_1705_;
v_isShared_1709_ = v_isSharedCheck_2238_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_a_1706_);
lean_dec(v___x_1705_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_2238_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1710_; uint8_t v___x_1711_; lean_object* v___x_1712_; 
v___x_1710_ = lean_box(0);
v___x_1711_ = 0;
v___x_1712_ = l_Lean_Meta_forallMetaTelescopeReducing(v_a_1706_, v___x_1710_, v___x_1711_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
if (lean_obj_tag(v___x_1712_) == 0)
{
lean_object* v_a_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_2229_; 
v_a_1713_ = lean_ctor_get(v___x_1712_, 0);
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_1712_);
if (v_isSharedCheck_2229_ == 0)
{
v___x_1715_ = v___x_1712_;
v_isShared_1716_ = v_isSharedCheck_2229_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_a_1713_);
lean_dec(v___x_1712_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_2229_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v_snd_1717_; lean_object* v_fst_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_2228_; 
v_snd_1717_ = lean_ctor_get(v_a_1713_, 1);
v_fst_1718_ = lean_ctor_get(v_a_1713_, 0);
v_isSharedCheck_2228_ = !lean_is_exclusive(v_a_1713_);
if (v_isSharedCheck_2228_ == 0)
{
v___x_1720_ = v_a_1713_;
v_isShared_1721_ = v_isSharedCheck_2228_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_snd_1717_);
lean_inc(v_fst_1718_);
lean_dec(v_a_1713_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_2228_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v_fst_1722_; lean_object* v_snd_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_2227_; 
v_fst_1722_ = lean_ctor_get(v_snd_1717_, 0);
v_snd_1723_ = lean_ctor_get(v_snd_1717_, 1);
v_isSharedCheck_2227_ = !lean_is_exclusive(v_snd_1717_);
if (v_isSharedCheck_2227_ == 0)
{
v___x_1725_ = v_snd_1717_;
v_isShared_1726_ = v_isSharedCheck_2227_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_snd_1723_);
lean_inc(v_fst_1722_);
lean_dec(v_snd_1717_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_2227_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
size_t v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v___y_1731_; lean_object* v___y_1732_; lean_object* v___y_1733_; lean_object* v___y_1734_; lean_object* v___y_1735_; lean_object* v_a_1736_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; uint8_t v___y_1768_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1845_; lean_object* v___y_1846_; lean_object* v___y_1847_; lean_object* v___y_1848_; lean_object* v___y_1849_; lean_object* v___y_1850_; lean_object* v___y_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v___y_1857_; lean_object* v___y_1858_; lean_object* v___y_1897_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v___y_1908_; lean_object* v___y_1909_; lean_object* v___y_1910_; lean_object* v_a_1911_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v_eNew_1964_; lean_object* v___y_1965_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1991_; lean_object* v___y_1992_; lean_object* v___y_1993_; lean_object* v___y_1994_; lean_object* v___y_1995_; lean_object* v___y_1996_; lean_object* v___y_1997_; lean_object* v___y_1998_; lean_object* v___y_1999_; lean_object* v___y_2000_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2123_; lean_object* v_heq_2124_; lean_object* v_heqType_2125_; lean_object* v_lhs_2126_; lean_object* v_rhs_2127_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; lean_object* v___y_2131_; lean_object* v_heq_2151_; lean_object* v_heqType_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2155_; lean_object* v___y_2156_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
lean_inc_ref(v_heq_1665_);
v___x_2208_ = l_Lean_mkAppN(v_heq_1665_, v_fst_1718_);
v___x_2209_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__41));
v___x_2210_ = lean_unsigned_to_nat(2u);
v___x_2211_ = l_Lean_Expr_isAppOfArity(v_snd_1723_, v___x_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
v_heq_2151_ = v___x_2208_;
v_heqType_2152_ = v_snd_1723_;
v___y_2153_ = v___y_1669_;
v___y_2154_ = v___y_1670_;
v___y_2155_ = v___y_1671_;
v___y_2156_ = v___y_1672_;
goto v___jp_2150_;
}
else
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2212_ = l_Lean_Expr_appFn_x21(v_snd_1723_);
v___x_2213_ = l_Lean_Expr_appArg_x21(v___x_2212_);
lean_dec_ref(v___x_2212_);
v___x_2214_ = l_Lean_Expr_appArg_x21(v_snd_1723_);
lean_dec(v_snd_1723_);
lean_inc_ref(v___x_2214_);
lean_inc_ref(v___x_2213_);
v___x_2215_ = l_Lean_Meta_mkEq(v___x_2213_, v___x_2214_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
if (lean_obj_tag(v___x_2215_) == 0)
{
lean_object* v_a_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v_a_2216_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_a_2216_);
lean_dec_ref_known(v___x_2215_, 1);
v___x_2217_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__44, &l_Lean_MVarId_rewrite___lam__1___closed__44_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__44);
v___x_2218_ = l_Lean_mkApp3(v___x_2217_, v___x_2213_, v___x_2214_, v___x_2208_);
v_heq_2151_ = v___x_2218_;
v_heqType_2152_ = v_a_2216_;
v___y_2153_ = v___y_1669_;
v___y_2154_ = v___y_1670_;
v___y_2155_ = v___y_1671_;
v___y_2156_ = v___y_1672_;
goto v___jp_2150_;
}
else
{
lean_object* v_a_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2226_; 
lean_dec_ref(v___x_2214_);
lean_dec_ref(v___x_2213_);
lean_dec_ref(v___x_2208_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2219_ = lean_ctor_get(v___x_2215_, 0);
v_isSharedCheck_2226_ = !lean_is_exclusive(v___x_2215_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2221_ = v___x_2215_;
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_a_2219_);
lean_dec(v___x_2215_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2224_; 
if (v_isShared_2222_ == 0)
{
v___x_2224_ = v___x_2221_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v_a_2219_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
return v___x_2224_;
}
}
}
}
v___jp_1727_:
{
lean_object* v___x_1737_; 
v___x_1737_ = l_Lean_Meta_appendParentTag(v_mvarId_1663_, v_fst_1718_, v_fst_1722_, v___y_1735_, v___y_1731_, v___y_1729_, v___y_1730_);
lean_dec(v_fst_1722_);
lean_dec(v_fst_1718_);
if (lean_obj_tag(v___x_1737_) == 0)
{
lean_object* v___x_1738_; 
lean_dec_ref_known(v___x_1737_, 1);
v___x_1738_ = l_Lean_Meta_getMVarsNoDelayed(v_heq_1665_, v___y_1735_, v___y_1731_, v___y_1729_, v___y_1730_);
if (lean_obj_tag(v___x_1738_) == 0)
{
lean_object* v_a_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v_a_1739_ = lean_ctor_get(v___x_1738_, 0);
lean_inc(v_a_1739_);
lean_dec_ref_known(v___x_1738_, 1);
v___x_1740_ = lean_array_get_size(v_a_1739_);
v___x_1741_ = lean_mk_empty_array_with_capacity(v___y_1733_);
v___x_1742_ = lean_nat_dec_lt(v___y_1733_, v___x_1740_);
if (v___x_1742_ == 0)
{
lean_dec(v_a_1739_);
v___y_1694_ = v_a_1736_;
v___y_1695_ = v___y_1732_;
v___y_1696_ = v___y_1734_;
v___y_1697_ = v___x_1741_;
goto v___jp_1693_;
}
else
{
size_t v___x_1743_; lean_object* v___x_1744_; 
v___x_1743_ = lean_usize_of_nat(v___x_1740_);
v___x_1744_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__5(v_a_1736_, v_a_1739_, v___y_1728_, v___x_1743_, v___x_1741_);
lean_dec(v_a_1739_);
v___y_1694_ = v_a_1736_;
v___y_1695_ = v___y_1732_;
v___y_1696_ = v___y_1734_;
v___y_1697_ = v___x_1744_;
goto v___jp_1693_;
}
}
else
{
lean_object* v_a_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1752_; 
lean_dec_ref(v_a_1736_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v___y_1732_);
v_a_1745_ = lean_ctor_get(v___x_1738_, 0);
v_isSharedCheck_1752_ = !lean_is_exclusive(v___x_1738_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1747_ = v___x_1738_;
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_a_1745_);
lean_dec(v___x_1738_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1750_; 
if (v_isShared_1748_ == 0)
{
v___x_1750_ = v___x_1747_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v_a_1745_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
}
else
{
lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1760_; 
lean_dec_ref(v_a_1736_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v___y_1732_);
lean_dec_ref(v_heq_1665_);
v_a_1753_ = lean_ctor_get(v___x_1737_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___x_1737_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1755_ = v___x_1737_;
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1737_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_a_1753_);
v___x_1758_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
return v___x_1758_;
}
}
}
}
v___jp_1761_:
{
uint8_t v___x_1769_; lean_object* v___x_1770_; 
v___x_1769_ = 0;
lean_inc(v_fst_1722_);
lean_inc(v_mvarId_1663_);
v___x_1770_ = l_Lean_Meta_postprocessAppMVars(v___x_1664_, v_mvarId_1663_, v_fst_1718_, v_fst_1722_, v___y_1768_, v___x_1769_, v___y_1767_, v___y_1764_, v___y_1762_, v___y_1763_);
if (lean_obj_tag(v___x_1770_) == 0)
{
size_t v_sz_1771_; size_t v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; uint8_t v___x_1777_; 
lean_dec_ref_known(v___x_1770_, 1);
v_sz_1771_ = lean_array_size(v_fst_1718_);
v___x_1772_ = ((size_t)0ULL);
lean_inc(v_fst_1718_);
v___x_1773_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_rewrite_spec__3(v_sz_1771_, v___x_1772_, v_fst_1718_);
v___x_1774_ = lean_unsigned_to_nat(0u);
v___x_1775_ = lean_array_get_size(v___x_1773_);
v___x_1776_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__4));
v___x_1777_ = lean_nat_dec_lt(v___x_1774_, v___x_1775_);
if (v___x_1777_ == 0)
{
lean_dec_ref(v___x_1773_);
v___y_1728_ = v___x_1772_;
v___y_1729_ = v___y_1762_;
v___y_1730_ = v___y_1763_;
v___y_1731_ = v___y_1764_;
v___y_1732_ = v___y_1765_;
v___y_1733_ = v___x_1774_;
v___y_1734_ = v___y_1766_;
v___y_1735_ = v___y_1767_;
v_a_1736_ = v___x_1776_;
goto v___jp_1727_;
}
else
{
size_t v___x_1778_; lean_object* v___x_1779_; 
v___x_1778_ = lean_usize_of_nat(v___x_1775_);
v___x_1779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_rewrite_spec__6(v___x_1773_, v___x_1772_, v___x_1778_, v___x_1776_, v___y_1767_, v___y_1764_, v___y_1762_, v___y_1763_);
lean_dec_ref(v___x_1773_);
if (lean_obj_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
lean_inc(v_a_1780_);
lean_dec_ref_known(v___x_1779_, 1);
v___y_1728_ = v___x_1772_;
v___y_1729_ = v___y_1762_;
v___y_1730_ = v___y_1763_;
v___y_1731_ = v___y_1764_;
v___y_1732_ = v___y_1765_;
v___y_1733_ = v___x_1774_;
v___y_1734_ = v___y_1766_;
v___y_1735_ = v___y_1767_;
v_a_1736_ = v_a_1780_;
goto v___jp_1727_;
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1788_; 
lean_dec_ref(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v_fst_1722_);
lean_dec(v_fst_1718_);
lean_dec_ref(v_heq_1665_);
lean_dec(v_mvarId_1663_);
v_a_1781_ = lean_ctor_get(v___x_1779_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1779_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1783_ = v___x_1779_;
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1779_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1786_; 
if (v_isShared_1784_ == 0)
{
v___x_1786_ = v___x_1783_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_a_1781_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
}
else
{
lean_object* v_a_1789_; lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1796_; 
lean_dec_ref(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v_fst_1722_);
lean_dec(v_fst_1718_);
lean_dec_ref(v_heq_1665_);
lean_dec(v_mvarId_1663_);
v_a_1789_ = lean_ctor_get(v___x_1770_, 0);
v_isSharedCheck_1796_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1796_ == 0)
{
v___x_1791_ = v___x_1770_;
v_isShared_1792_ = v_isSharedCheck_1796_;
goto v_resetjp_1790_;
}
else
{
lean_inc(v_a_1789_);
lean_dec(v___x_1770_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1796_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
lean_object* v___x_1794_; 
if (v_isShared_1792_ == 0)
{
v___x_1794_ = v___x_1791_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v_a_1789_);
v___x_1794_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
return v___x_1794_;
}
}
}
}
v___jp_1797_:
{
lean_object* v___x_1809_; 
lean_inc_ref(v___y_1803_);
v___x_1809_ = l_Lean_Meta_getLevel(v___y_1803_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_);
if (lean_obj_tag(v___x_1809_) == 0)
{
lean_object* v_a_1810_; lean_object* v___x_1811_; 
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_a_1810_);
lean_dec_ref_known(v___x_1809_, 1);
lean_inc_ref(v___y_1801_);
v___x_1811_ = l_Lean_Meta_getLevel(v___y_1801_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_);
if (lean_obj_tag(v___x_1811_) == 0)
{
lean_object* v_a_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1816_; 
v_a_1812_ = lean_ctor_get(v___x_1811_, 0);
lean_inc(v_a_1812_);
lean_dec_ref_known(v___x_1811_, 1);
v___x_1813_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__6));
v___x_1814_ = lean_box(0);
if (v_isShared_1726_ == 0)
{
lean_ctor_set_tag(v___x_1725_, 1);
lean_ctor_set(v___x_1725_, 1, v___x_1814_);
lean_ctor_set(v___x_1725_, 0, v_a_1812_);
v___x_1816_ = v___x_1725_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v_a_1812_);
lean_ctor_set(v_reuseFailAlloc_1827_, 1, v___x_1814_);
v___x_1816_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
lean_object* v___x_1818_; 
if (v_isShared_1721_ == 0)
{
lean_ctor_set_tag(v___x_1720_, 1);
lean_ctor_set(v___x_1720_, 1, v___x_1816_);
lean_ctor_set(v___x_1720_, 0, v_a_1810_);
v___x_1818_ = v___x_1720_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1810_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v___x_1816_);
v___x_1818_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1819_ = l_Lean_Expr_const___override(v___x_1813_, v___x_1818_);
v___x_1820_ = l_Lean_mkApp6(v___x_1819_, v___y_1803_, v___y_1801_, v___y_1799_, v___y_1800_, v___y_1804_, v___y_1798_);
v___x_1821_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1807_);
v___x_1822_ = l_Lean_Meta_tactic_skipAssignedInstances;
v___x_1823_ = l_Lean_Option_get___at___00Lean_MVarId_rewrite_spec__7(v___x_1821_, v___x_1822_);
lean_dec_ref(v___x_1821_);
if (v___x_1823_ == 0)
{
uint8_t v___x_1824_; 
v___x_1824_ = 1;
v___y_1762_ = v___y_1807_;
v___y_1763_ = v___y_1808_;
v___y_1764_ = v___y_1806_;
v___y_1765_ = v___y_1802_;
v___y_1766_ = v___x_1820_;
v___y_1767_ = v___y_1805_;
v___y_1768_ = v___x_1824_;
goto v___jp_1761_;
}
else
{
uint8_t v___x_1825_; 
v___x_1825_ = 0;
v___y_1762_ = v___y_1807_;
v___y_1763_ = v___y_1808_;
v___y_1764_ = v___y_1806_;
v___y_1765_ = v___y_1802_;
v___y_1766_ = v___x_1820_;
v___y_1767_ = v___y_1805_;
v___y_1768_ = v___x_1825_;
goto v___jp_1761_;
}
}
}
}
else
{
lean_object* v_a_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1835_; 
lean_dec(v_a_1810_);
lean_dec_ref(v___y_1804_);
lean_dec_ref(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_1828_ = lean_ctor_get(v___x_1811_, 0);
v_isSharedCheck_1835_ = !lean_is_exclusive(v___x_1811_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1830_ = v___x_1811_;
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_a_1828_);
lean_dec(v___x_1811_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1833_; 
if (v_isShared_1831_ == 0)
{
v___x_1833_ = v___x_1830_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_a_1828_);
v___x_1833_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
return v___x_1833_;
}
}
}
}
else
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1843_; 
lean_dec_ref(v___y_1804_);
lean_dec_ref(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_1836_ = lean_ctor_get(v___x_1809_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v___x_1809_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1838_ = v___x_1809_;
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1809_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1841_; 
if (v_isShared_1839_ == 0)
{
v___x_1841_ = v___x_1838_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_a_1836_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
}
v___jp_1844_:
{
lean_object* v___x_1859_; 
lean_inc_ref(v___y_1857_);
v___x_1859_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f_spec__0___redArg(v___y_1853_, v___y_1857_, v___y_1851_, v___y_1855_, v___y_1847_, v___y_1856_, v___y_1854_);
if (lean_obj_tag(v___x_1859_) == 0)
{
lean_object* v_a_1860_; uint8_t v___x_1861_; 
v_a_1860_ = lean_ctor_get(v___x_1859_, 0);
lean_inc(v_a_1860_);
lean_dec_ref_known(v___x_1859_, 1);
v___x_1861_ = lean_unbox(v_a_1860_);
lean_dec(v_a_1860_);
if (v___x_1861_ == 0)
{
lean_object* v___x_1863_; 
lean_inc(v_mvarId_1663_);
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 1);
lean_ctor_set(v___x_1708_, 0, v_mvarId_1663_);
v___x_1863_ = v___x_1708_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v_mvarId_1663_);
v___x_1863_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1864_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__8, &l_Lean_MVarId_rewrite___lam__1___closed__8_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__8);
lean_inc_ref(v___y_1858_);
v___x_1865_ = l_Lean_MessageData_ofExpr(v___y_1858_);
v___x_1866_ = l_Lean_indentD(v___x_1865_);
v___x_1867_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1864_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
v___x_1868_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__10, &l_Lean_MVarId_rewrite___lam__1___closed__10_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__10);
v___x_1869_ = l_Lean_indentExpr(v___y_1850_);
v___x_1870_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1868_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
v___x_1871_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__12, &l_Lean_MVarId_rewrite___lam__1___closed__12_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__12);
v___x_1872_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1870_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
lean_inc_ref(v___y_1846_);
v___x_1873_ = l_Lean_indentExpr(v___y_1846_);
v___x_1874_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1872_);
lean_ctor_set(v___x_1874_, 1, v___x_1873_);
v___x_1875_ = l_Lean_MessageData_note(v___x_1874_);
v___x_1876_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1867_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
v___x_1877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1876_);
lean_inc(v___x_1664_);
v___x_1878_ = l_Lean_Meta_throwTacticEx___redArg(v___x_1664_, v___x_1863_, v___x_1877_, v___y_1855_, v___y_1847_, v___y_1856_, v___y_1854_);
lean_dec_ref_known(v___x_1877_, 1);
if (lean_obj_tag(v___x_1878_) == 0)
{
lean_dec_ref_known(v___x_1878_, 1);
v___y_1798_ = v___y_1845_;
v___y_1799_ = v___y_1846_;
v___y_1800_ = v___y_1848_;
v___y_1801_ = v___y_1849_;
v___y_1802_ = v___y_1852_;
v___y_1803_ = v___y_1857_;
v___y_1804_ = v___y_1858_;
v___y_1805_ = v___y_1855_;
v___y_1806_ = v___y_1847_;
v___y_1807_ = v___y_1856_;
v___y_1808_ = v___y_1854_;
goto v___jp_1797_;
}
else
{
lean_object* v_a_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1886_; 
lean_dec_ref(v___y_1858_);
lean_dec_ref(v___y_1857_);
lean_dec_ref(v___y_1852_);
lean_dec_ref(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec_ref(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_1879_ = lean_ctor_get(v___x_1878_, 0);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1878_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1881_ = v___x_1878_;
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_a_1879_);
lean_dec(v___x_1878_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1884_; 
if (v_isShared_1882_ == 0)
{
v___x_1884_ = v___x_1881_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v_a_1879_);
v___x_1884_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
return v___x_1884_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1850_);
lean_del_object(v___x_1708_);
v___y_1798_ = v___y_1845_;
v___y_1799_ = v___y_1846_;
v___y_1800_ = v___y_1848_;
v___y_1801_ = v___y_1849_;
v___y_1802_ = v___y_1852_;
v___y_1803_ = v___y_1857_;
v___y_1804_ = v___y_1858_;
v___y_1805_ = v___y_1855_;
v___y_1806_ = v___y_1847_;
v___y_1807_ = v___y_1856_;
v___y_1808_ = v___y_1854_;
goto v___jp_1797_;
}
}
else
{
lean_object* v_a_1888_; lean_object* v___x_1890_; uint8_t v_isShared_1891_; uint8_t v_isSharedCheck_1895_; 
lean_dec_ref(v___y_1858_);
lean_dec_ref(v___y_1857_);
lean_dec_ref(v___y_1852_);
lean_dec_ref(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec_ref(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_1888_ = lean_ctor_get(v___x_1859_, 0);
v_isSharedCheck_1895_ = !lean_is_exclusive(v___x_1859_);
if (v_isSharedCheck_1895_ == 0)
{
v___x_1890_ = v___x_1859_;
v_isShared_1891_ = v_isSharedCheck_1895_;
goto v_resetjp_1889_;
}
else
{
lean_inc(v_a_1888_);
lean_dec(v___x_1859_);
v___x_1890_ = lean_box(0);
v_isShared_1891_ = v_isSharedCheck_1895_;
goto v_resetjp_1889_;
}
v_resetjp_1889_:
{
lean_object* v___x_1893_; 
if (v_isShared_1891_ == 0)
{
v___x_1893_ = v___x_1890_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v_a_1888_);
v___x_1893_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
return v___x_1893_;
}
}
}
}
v___jp_1896_:
{
uint8_t v___x_1912_; 
v___x_1912_ = l_Lean_Exception_isInterrupt(v_a_1911_);
if (v___x_1912_ == 0)
{
uint8_t v___x_1913_; 
lean_inc_ref(v_a_1911_);
v___x_1913_ = l_Lean_Exception_isRuntime(v_a_1911_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
lean_del_object(v___x_1715_);
lean_inc(v_mvarId_1663_);
v___x_1914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1914_, 0, v_mvarId_1663_);
v___x_1915_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__14, &l_Lean_MVarId_rewrite___lam__1___closed__14_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__14);
lean_inc_ref(v___y_1910_);
v___x_1916_ = l_Lean_MessageData_ofExpr(v___y_1910_);
v___x_1917_ = l_Lean_indentD(v___x_1916_);
v___x_1918_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1915_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
v___x_1919_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__16, &l_Lean_MVarId_rewrite___lam__1___closed__16_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__16);
v___x_1920_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1918_);
lean_ctor_set(v___x_1920_, 1, v___x_1919_);
v___x_1921_ = l_Lean_Exception_toMessageData(v_a_1911_);
lean_dec_ref(v_a_1911_);
v___x_1922_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1920_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__18, &l_Lean_MVarId_rewrite___lam__1___closed__18_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__18);
v___x_1924_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1922_);
lean_ctor_set(v___x_1924_, 1, v___x_1923_);
v___x_1925_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__6));
v___x_1926_ = l_Lean_MessageData_ofConstName(v___x_1925_, v___x_1913_);
v___x_1927_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1924_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___x_1928_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__20, &l_Lean_MVarId_rewrite___lam__1___closed__20_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__20);
v___x_1929_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1927_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
v___x_1930_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__23));
v___x_1931_ = l_Lean_MessageData_ofConstName(v___x_1930_, v___x_1913_);
v___x_1932_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1929_);
lean_ctor_set(v___x_1932_, 1, v___x_1931_);
v___x_1933_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__25, &l_Lean_MVarId_rewrite___lam__1___closed__25_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__25);
v___x_1934_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1932_);
lean_ctor_set(v___x_1934_, 1, v___x_1933_);
v___x_1935_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__27));
v___x_1936_ = l_Lean_MessageData_ofConstName(v___x_1935_, v___x_1913_);
v___x_1937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1934_);
lean_ctor_set(v___x_1937_, 1, v___x_1936_);
v___x_1938_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__29, &l_Lean_MVarId_rewrite___lam__1___closed__29_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__29);
v___x_1939_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1937_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___x_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1939_);
lean_inc(v___x_1664_);
v___x_1941_ = l_Lean_Meta_throwTacticEx___redArg(v___x_1664_, v___x_1914_, v___x_1940_, v___y_1907_, v___y_1899_, v___y_1908_, v___y_1905_);
lean_dec_ref_known(v___x_1940_, 1);
if (lean_obj_tag(v___x_1941_) == 0)
{
lean_dec_ref_known(v___x_1941_, 1);
v___y_1845_ = v___y_1897_;
v___y_1846_ = v___y_1898_;
v___y_1847_ = v___y_1899_;
v___y_1848_ = v___y_1900_;
v___y_1849_ = v___y_1901_;
v___y_1850_ = v___y_1902_;
v___y_1851_ = v___y_1903_;
v___y_1852_ = v___y_1904_;
v___y_1853_ = v___y_1906_;
v___y_1854_ = v___y_1905_;
v___y_1855_ = v___y_1907_;
v___y_1856_ = v___y_1908_;
v___y_1857_ = v___y_1909_;
v___y_1858_ = v___y_1910_;
goto v___jp_1844_;
}
else
{
lean_object* v_a_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1949_; 
lean_dec_ref(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec_ref(v___y_1898_);
lean_dec_ref(v___y_1897_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_1942_ = lean_ctor_get(v___x_1941_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1944_ = v___x_1941_;
v_isShared_1945_ = v_isSharedCheck_1949_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_a_1942_);
lean_dec(v___x_1941_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1949_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v___x_1947_; 
if (v_isShared_1945_ == 0)
{
v___x_1947_ = v___x_1944_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_a_1942_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
}
}
else
{
lean_object* v___x_1951_; 
lean_dec_ref(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec_ref(v___y_1898_);
lean_dec_ref(v___y_1897_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set_tag(v___x_1715_, 1);
lean_ctor_set(v___x_1715_, 0, v_a_1911_);
v___x_1951_ = v___x_1715_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_a_1911_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
else
{
lean_object* v___x_1954_; 
lean_dec_ref(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec_ref(v___y_1898_);
lean_dec_ref(v___y_1897_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set_tag(v___x_1715_, 1);
lean_ctor_set(v___x_1715_, 0, v_a_1911_);
v___x_1954_ = v___x_1715_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v_a_1911_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return v___x_1954_;
}
}
}
v___jp_1956_:
{
lean_object* v___x_1969_; 
lean_inc_ref(v___y_1962_);
v___x_1969_ = lean_infer_type(v___y_1962_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
if (lean_obj_tag(v___x_1969_) == 0)
{
lean_object* v_a_1970_; lean_object* v___f_1971_; lean_object* v___x_1972_; uint8_t v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; 
v_a_1970_ = lean_ctor_get(v___x_1969_, 0);
lean_inc_n(v_a_1970_, 2);
lean_dec_ref_known(v___x_1969_, 1);
v___f_1971_ = lean_alloc_closure((void*)(l_Lean_MVarId_rewrite___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1971_, 0, v___y_1957_);
lean_closure_set(v___f_1971_, 1, v_a_1970_);
v___x_1972_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f___closed__1));
v___x_1973_ = 0;
lean_inc_ref(v___y_1959_);
lean_inc_ref_n(v___y_1963_, 2);
v___x_1974_ = l_Lean_mkLambda(v___x_1972_, v___x_1973_, v___y_1963_, v___y_1959_);
v___x_1975_ = l___private_Lean_Meta_Tactic_Rewrite_0__Lean_Meta_checkMotive_x3f(v___y_1963_, v___y_1959_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
if (lean_obj_tag(v___x_1975_) == 0)
{
lean_object* v_a_1976_; uint8_t v___x_1977_; 
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_1976_);
lean_dec_ref_known(v___x_1975_, 1);
v___x_1977_ = lean_unbox(v_a_1976_);
lean_dec(v_a_1976_);
if (v___x_1977_ == 0)
{
uint8_t v___x_1978_; lean_object* v___x_1979_; 
v___x_1978_ = 0;
lean_inc_ref(v___x_1974_);
v___x_1979_ = l_Lean_Meta_check(v___x_1974_, v___x_1978_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
if (lean_obj_tag(v___x_1979_) == 0)
{
lean_dec_ref_known(v___x_1979_, 1);
lean_del_object(v___x_1715_);
v___y_1845_ = v___y_1958_;
v___y_1846_ = v___y_1960_;
v___y_1847_ = v___y_1966_;
v___y_1848_ = v___y_1961_;
v___y_1849_ = v_a_1970_;
v___y_1850_ = v___y_1962_;
v___y_1851_ = v___f_1971_;
v___y_1852_ = v_eNew_1964_;
v___y_1853_ = v___x_1972_;
v___y_1854_ = v___y_1968_;
v___y_1855_ = v___y_1965_;
v___y_1856_ = v___y_1967_;
v___y_1857_ = v___y_1963_;
v___y_1858_ = v___x_1974_;
goto v___jp_1844_;
}
else
{
lean_object* v_a_1980_; 
v_a_1980_ = lean_ctor_get(v___x_1979_, 0);
lean_inc(v_a_1980_);
lean_dec_ref_known(v___x_1979_, 1);
v___y_1897_ = v___y_1958_;
v___y_1898_ = v___y_1960_;
v___y_1899_ = v___y_1966_;
v___y_1900_ = v___y_1961_;
v___y_1901_ = v_a_1970_;
v___y_1902_ = v___y_1962_;
v___y_1903_ = v___f_1971_;
v___y_1904_ = v_eNew_1964_;
v___y_1905_ = v___y_1968_;
v___y_1906_ = v___x_1972_;
v___y_1907_ = v___y_1965_;
v___y_1908_ = v___y_1967_;
v___y_1909_ = v___y_1963_;
v___y_1910_ = v___x_1974_;
v_a_1911_ = v_a_1980_;
goto v___jp_1896_;
}
}
else
{
lean_del_object(v___x_1715_);
v___y_1845_ = v___y_1958_;
v___y_1846_ = v___y_1960_;
v___y_1847_ = v___y_1966_;
v___y_1848_ = v___y_1961_;
v___y_1849_ = v_a_1970_;
v___y_1850_ = v___y_1962_;
v___y_1851_ = v___f_1971_;
v___y_1852_ = v_eNew_1964_;
v___y_1853_ = v___x_1972_;
v___y_1854_ = v___y_1968_;
v___y_1855_ = v___y_1965_;
v___y_1856_ = v___y_1967_;
v___y_1857_ = v___y_1963_;
v___y_1858_ = v___x_1974_;
goto v___jp_1844_;
}
}
else
{
lean_object* v_a_1981_; 
v_a_1981_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_1981_);
lean_dec_ref_known(v___x_1975_, 1);
v___y_1897_ = v___y_1958_;
v___y_1898_ = v___y_1960_;
v___y_1899_ = v___y_1966_;
v___y_1900_ = v___y_1961_;
v___y_1901_ = v_a_1970_;
v___y_1902_ = v___y_1962_;
v___y_1903_ = v___f_1971_;
v___y_1904_ = v_eNew_1964_;
v___y_1905_ = v___y_1968_;
v___y_1906_ = v___x_1972_;
v___y_1907_ = v___y_1965_;
v___y_1908_ = v___y_1967_;
v___y_1909_ = v___y_1963_;
v___y_1910_ = v___x_1974_;
v_a_1911_ = v_a_1981_;
goto v___jp_1896_;
}
}
else
{
lean_object* v_a_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_1989_; 
lean_dec_ref(v_eNew_1964_);
lean_dec_ref(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec_ref(v___y_1961_);
lean_dec_ref(v___y_1960_);
lean_dec_ref(v___y_1959_);
lean_dec_ref(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_1982_ = lean_ctor_get(v___x_1969_, 0);
v_isSharedCheck_1989_ = !lean_is_exclusive(v___x_1969_);
if (v_isSharedCheck_1989_ == 0)
{
v___x_1984_ = v___x_1969_;
v_isShared_1985_ = v_isSharedCheck_1989_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_a_1982_);
lean_dec(v___x_1969_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_1989_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v___x_1987_; 
if (v_isShared_1985_ == 0)
{
v___x_1987_ = v___x_1984_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v_a_1982_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
v___jp_1990_:
{
lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v_a_2003_; uint8_t v___x_2004_; 
v___x_2001_ = lean_expr_instantiate1(v___y_1991_, v___y_1994_);
v___x_2002_ = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v___x_2001_, v___y_1998_);
v_a_2003_ = lean_ctor_get(v___x_2002_, 0);
lean_inc(v_a_2003_);
lean_dec_ref(v___x_2002_);
v___x_2004_ = l_Lean_Expr_hasBinderNameHint(v___y_1994_);
if (v___x_2004_ == 0)
{
lean_inc_ref(v___y_1991_);
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1991_;
v___y_1960_ = v___y_1993_;
v___y_1961_ = v___y_1994_;
v___y_1962_ = v___y_1995_;
v___y_1963_ = v___y_1996_;
v_eNew_1964_ = v_a_2003_;
v___y_1965_ = v___y_1997_;
v___y_1966_ = v___y_1998_;
v___y_1967_ = v___y_1999_;
v___y_1968_ = v___y_2000_;
goto v___jp_1956_;
}
else
{
lean_object* v___x_2005_; 
v___x_2005_ = l_Lean_Expr_resolveBinderNameHint(v_a_2003_, v___y_1999_, v___y_2000_);
if (lean_obj_tag(v___x_2005_) == 0)
{
lean_object* v_a_2006_; 
v_a_2006_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_a_2006_);
lean_dec_ref_known(v___x_2005_, 1);
lean_inc_ref(v___y_1991_);
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1991_;
v___y_1960_ = v___y_1993_;
v___y_1961_ = v___y_1994_;
v___y_1962_ = v___y_1995_;
v___y_1963_ = v___y_1996_;
v_eNew_1964_ = v_a_2006_;
v___y_1965_ = v___y_1997_;
v___y_1966_ = v___y_1998_;
v___y_1967_ = v___y_1999_;
v___y_1968_ = v___y_2000_;
goto v___jp_1956_;
}
else
{
lean_object* v_a_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2014_; 
lean_dec_ref(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec_ref(v___y_1994_);
lean_dec_ref(v___y_1993_);
lean_dec_ref(v___y_1992_);
lean_dec_ref(v___y_1991_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2007_ = lean_ctor_get(v___x_2005_, 0);
v_isSharedCheck_2014_ = !lean_is_exclusive(v___x_2005_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_2009_ = v___x_2005_;
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_a_2007_);
lean_dec(v___x_2005_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
if (v_isShared_2010_ == 0)
{
v___x_2012_ = v___x_2009_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_a_2007_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
}
v___jp_2015_:
{
lean_object* v___x_2024_; lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2121_; 
v___x_2024_ = l_Lean_instantiateMVars___at___00Lean_MVarId_rewrite_spec__1___redArg(v_e_1666_, v___y_2021_);
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2027_ = v___x_2024_;
v_isShared_2028_ = v_isSharedCheck_2121_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_dec(v___x_2024_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2121_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
uint8_t v_transparency_2029_; uint8_t v_offsetCnstrs_2030_; lean_object* v_occs_2031_; lean_object* v___x_2032_; uint8_t v_foApprox_2033_; uint8_t v_ctxApprox_2034_; uint8_t v_quasiPatternApprox_2035_; uint8_t v_constApprox_2036_; uint8_t v_isDefEqStuckEx_2037_; uint8_t v_unificationHints_2038_; uint8_t v_proofIrrelevance_2039_; uint8_t v_assignSyntheticOpaque_2040_; uint8_t v_etaStruct_2041_; uint8_t v_univApprox_2042_; uint8_t v_iota_2043_; uint8_t v_beta_2044_; uint8_t v_proj_2045_; uint8_t v_zeta_2046_; uint8_t v_zetaDelta_2047_; uint8_t v_zetaUnused_2048_; uint8_t v_zetaHave_2049_; uint8_t v_canUnfoldPredicateConfig_2050_; uint8_t v_stringLitToCtor_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2120_; 
v_transparency_2029_ = lean_ctor_get_uint8(v_config_1667_, sizeof(void*)*1);
v_offsetCnstrs_2030_ = lean_ctor_get_uint8(v_config_1667_, sizeof(void*)*1 + 1);
v_occs_2031_ = lean_ctor_get(v_config_1667_, 0);
lean_inc(v_occs_2031_);
lean_dec_ref(v_config_1667_);
v___x_2032_ = l_Lean_Meta_Context_config(v___y_2020_);
v_foApprox_2033_ = lean_ctor_get_uint8(v___x_2032_, 0);
v_ctxApprox_2034_ = lean_ctor_get_uint8(v___x_2032_, 1);
v_quasiPatternApprox_2035_ = lean_ctor_get_uint8(v___x_2032_, 2);
v_constApprox_2036_ = lean_ctor_get_uint8(v___x_2032_, 3);
v_isDefEqStuckEx_2037_ = lean_ctor_get_uint8(v___x_2032_, 4);
v_unificationHints_2038_ = lean_ctor_get_uint8(v___x_2032_, 5);
v_proofIrrelevance_2039_ = lean_ctor_get_uint8(v___x_2032_, 6);
v_assignSyntheticOpaque_2040_ = lean_ctor_get_uint8(v___x_2032_, 7);
v_etaStruct_2041_ = lean_ctor_get_uint8(v___x_2032_, 10);
v_univApprox_2042_ = lean_ctor_get_uint8(v___x_2032_, 11);
v_iota_2043_ = lean_ctor_get_uint8(v___x_2032_, 12);
v_beta_2044_ = lean_ctor_get_uint8(v___x_2032_, 13);
v_proj_2045_ = lean_ctor_get_uint8(v___x_2032_, 14);
v_zeta_2046_ = lean_ctor_get_uint8(v___x_2032_, 15);
v_zetaDelta_2047_ = lean_ctor_get_uint8(v___x_2032_, 16);
v_zetaUnused_2048_ = lean_ctor_get_uint8(v___x_2032_, 17);
v_zetaHave_2049_ = lean_ctor_get_uint8(v___x_2032_, 18);
v_canUnfoldPredicateConfig_2050_ = lean_ctor_get_uint8(v___x_2032_, 19);
v_stringLitToCtor_2051_ = lean_ctor_get_uint8(v___x_2032_, 20);
v_isSharedCheck_2120_ = !lean_is_exclusive(v___x_2032_);
if (v_isSharedCheck_2120_ == 0)
{
v___x_2053_ = v___x_2032_;
v_isShared_2054_ = v_isSharedCheck_2120_;
goto v_resetjp_2052_;
}
else
{
lean_dec(v___x_2032_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2120_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
uint8_t v_trackZetaDelta_2055_; lean_object* v_zetaDeltaSet_2056_; lean_object* v_lctx_2057_; lean_object* v_localInstances_2058_; lean_object* v_defEqCtx_x3f_2059_; lean_object* v_synthPendingDepth_2060_; lean_object* v_customCanUnfoldPredicate_x3f_2061_; uint8_t v_univApprox_2062_; uint8_t v_inTypeClassResolution_2063_; uint8_t v_cacheInferType_2064_; lean_object* v___x_2066_; 
v_trackZetaDelta_2055_ = lean_ctor_get_uint8(v___y_2020_, sizeof(void*)*7);
v_zetaDeltaSet_2056_ = lean_ctor_get(v___y_2020_, 1);
v_lctx_2057_ = lean_ctor_get(v___y_2020_, 2);
v_localInstances_2058_ = lean_ctor_get(v___y_2020_, 3);
v_defEqCtx_x3f_2059_ = lean_ctor_get(v___y_2020_, 4);
v_synthPendingDepth_2060_ = lean_ctor_get(v___y_2020_, 5);
v_customCanUnfoldPredicate_x3f_2061_ = lean_ctor_get(v___y_2020_, 6);
v_univApprox_2062_ = lean_ctor_get_uint8(v___y_2020_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2063_ = lean_ctor_get_uint8(v___y_2020_, sizeof(void*)*7 + 2);
v_cacheInferType_2064_ = lean_ctor_get_uint8(v___y_2020_, sizeof(void*)*7 + 3);
if (v_isShared_2054_ == 0)
{
v___x_2066_ = v___x_2053_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 0, v_foApprox_2033_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 1, v_ctxApprox_2034_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 2, v_quasiPatternApprox_2035_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 3, v_constApprox_2036_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 4, v_isDefEqStuckEx_2037_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 5, v_unificationHints_2038_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 6, v_proofIrrelevance_2039_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 7, v_assignSyntheticOpaque_2040_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 10, v_etaStruct_2041_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 11, v_univApprox_2042_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 12, v_iota_2043_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 13, v_beta_2044_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 14, v_proj_2045_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 15, v_zeta_2046_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 16, v_zetaDelta_2047_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 17, v_zetaUnused_2048_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 18, v_zetaHave_2049_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 19, v_canUnfoldPredicateConfig_2050_);
lean_ctor_set_uint8(v_reuseFailAlloc_2119_, 20, v_stringLitToCtor_2051_);
v___x_2066_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
uint64_t v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; 
lean_ctor_set_uint8(v___x_2066_, 8, v_offsetCnstrs_2030_);
lean_ctor_set_uint8(v___x_2066_, 9, v_transparency_2029_);
v___x_2067_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2066_);
v___x_2068_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2068_, 0, v___x_2066_);
lean_ctor_set_uint64(v___x_2068_, sizeof(void*)*1, v___x_2067_);
lean_inc(v_customCanUnfoldPredicate_x3f_2061_);
lean_inc(v_synthPendingDepth_2060_);
lean_inc(v_defEqCtx_x3f_2059_);
lean_inc_ref(v_localInstances_2058_);
lean_inc_ref(v_lctx_2057_);
lean_inc(v_zetaDeltaSet_2056_);
v___x_2069_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
lean_ctor_set(v___x_2069_, 1, v_zetaDeltaSet_2056_);
lean_ctor_set(v___x_2069_, 2, v_lctx_2057_);
lean_ctor_set(v___x_2069_, 3, v_localInstances_2058_);
lean_ctor_set(v___x_2069_, 4, v_defEqCtx_x3f_2059_);
lean_ctor_set(v___x_2069_, 5, v_synthPendingDepth_2060_);
lean_ctor_set(v___x_2069_, 6, v_customCanUnfoldPredicate_x3f_2061_);
lean_ctor_set_uint8(v___x_2069_, sizeof(void*)*7, v_trackZetaDelta_2055_);
lean_ctor_set_uint8(v___x_2069_, sizeof(void*)*7 + 1, v_univApprox_2062_);
lean_ctor_set_uint8(v___x_2069_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2063_);
lean_ctor_set_uint8(v___x_2069_, sizeof(void*)*7 + 3, v_cacheInferType_2064_);
lean_inc_ref(v___y_2017_);
lean_inc(v_a_2025_);
v___x_2070_ = l_Lean_Meta_kabstract(v_a_2025_, v___y_2017_, v_occs_2031_, v___x_2069_, v___y_2021_, v___y_2022_, v___y_2023_);
if (lean_obj_tag(v___x_2070_) == 0)
{
lean_object* v_a_2071_; uint8_t v___x_2072_; 
v_a_2071_ = lean_ctor_get(v___x_2070_, 0);
lean_inc(v_a_2071_);
lean_dec_ref_known(v___x_2070_, 1);
v___x_2072_ = l_Lean_Expr_hasLooseBVars(v_a_2071_);
if (v___x_2072_ == 0)
{
lean_object* v___x_2073_; 
lean_inc_ref(v___y_2017_);
lean_inc(v_a_2025_);
v___x_2073_ = l_Lean_Meta_addPPExplicitToExposeDiff(v_a_2025_, v___y_2017_, v___x_2069_, v___y_2021_, v___y_2022_, v___y_2023_);
lean_dec_ref_known(v___x_2069_, 7);
if (lean_obj_tag(v___x_2073_) == 0)
{
lean_object* v_a_2074_; lean_object* v_fst_2075_; lean_object* v_snd_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2102_; 
v_a_2074_ = lean_ctor_get(v___x_2073_, 0);
lean_inc(v_a_2074_);
lean_dec_ref_known(v___x_2073_, 1);
v_fst_2075_ = lean_ctor_get(v_a_2074_, 0);
v_snd_2076_ = lean_ctor_get(v_a_2074_, 1);
v_isSharedCheck_2102_ = !lean_is_exclusive(v_a_2074_);
if (v_isSharedCheck_2102_ == 0)
{
v___x_2078_ = v_a_2074_;
v_isShared_2079_ = v_isSharedCheck_2102_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_snd_2076_);
lean_inc(v_fst_2075_);
lean_dec(v_a_2074_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2102_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2081_; 
lean_inc(v_mvarId_1663_);
if (v_isShared_2028_ == 0)
{
lean_ctor_set_tag(v___x_2027_, 1);
lean_ctor_set(v___x_2027_, 0, v_mvarId_1663_);
v___x_2081_ = v___x_2027_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v_mvarId_1663_);
v___x_2081_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2085_; 
v___x_2082_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__31, &l_Lean_MVarId_rewrite___lam__1___closed__31_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__31);
v___x_2083_ = l_Lean_indentExpr(v_snd_2076_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set_tag(v___x_2078_, 7);
lean_ctor_set(v___x_2078_, 1, v___x_2083_);
lean_ctor_set(v___x_2078_, 0, v___x_2082_);
v___x_2085_ = v___x_2078_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v___x_2082_);
lean_ctor_set(v_reuseFailAlloc_2100_, 1, v___x_2083_);
v___x_2085_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2086_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__33, &l_Lean_MVarId_rewrite___lam__1___closed__33_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__33);
v___x_2087_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2085_);
lean_ctor_set(v___x_2087_, 1, v___x_2086_);
v___x_2088_ = l_Lean_indentExpr(v_fst_2075_);
v___x_2089_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2087_);
lean_ctor_set(v___x_2089_, 1, v___x_2088_);
v___x_2090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
lean_inc(v___x_1664_);
v___x_2091_ = l_Lean_Meta_throwTacticEx___redArg(v___x_1664_, v___x_2081_, v___x_2090_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
lean_dec_ref_known(v___x_2090_, 1);
if (lean_obj_tag(v___x_2091_) == 0)
{
lean_dec_ref_known(v___x_2091_, 1);
v___y_1991_ = v_a_2071_;
v___y_1992_ = v___y_2016_;
v___y_1993_ = v___y_2017_;
v___y_1994_ = v___y_2018_;
v___y_1995_ = v_a_2025_;
v___y_1996_ = v___y_2019_;
v___y_1997_ = v___y_2020_;
v___y_1998_ = v___y_2021_;
v___y_1999_ = v___y_2022_;
v___y_2000_ = v___y_2023_;
goto v___jp_1990_;
}
else
{
lean_object* v_a_2092_; lean_object* v___x_2094_; uint8_t v_isShared_2095_; uint8_t v_isSharedCheck_2099_; 
lean_dec(v_a_2071_);
lean_dec(v_a_2025_);
lean_dec_ref(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2092_ = lean_ctor_get(v___x_2091_, 0);
v_isSharedCheck_2099_ = !lean_is_exclusive(v___x_2091_);
if (v_isSharedCheck_2099_ == 0)
{
v___x_2094_ = v___x_2091_;
v_isShared_2095_ = v_isSharedCheck_2099_;
goto v_resetjp_2093_;
}
else
{
lean_inc(v_a_2092_);
lean_dec(v___x_2091_);
v___x_2094_ = lean_box(0);
v_isShared_2095_ = v_isSharedCheck_2099_;
goto v_resetjp_2093_;
}
v_resetjp_2093_:
{
lean_object* v___x_2097_; 
if (v_isShared_2095_ == 0)
{
v___x_2097_ = v___x_2094_;
goto v_reusejp_2096_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v_a_2092_);
v___x_2097_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2096_;
}
v_reusejp_2096_:
{
return v___x_2097_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2110_; 
lean_dec(v_a_2071_);
lean_del_object(v___x_2027_);
lean_dec(v_a_2025_);
lean_dec_ref(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2103_ = lean_ctor_get(v___x_2073_, 0);
v_isSharedCheck_2110_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2110_ == 0)
{
v___x_2105_ = v___x_2073_;
v_isShared_2106_ = v_isSharedCheck_2110_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_a_2103_);
lean_dec(v___x_2073_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2110_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v___x_2108_; 
if (v_isShared_2106_ == 0)
{
v___x_2108_ = v___x_2105_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v_a_2103_);
v___x_2108_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
return v___x_2108_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_2069_, 7);
lean_del_object(v___x_2027_);
v___y_1991_ = v_a_2071_;
v___y_1992_ = v___y_2016_;
v___y_1993_ = v___y_2017_;
v___y_1994_ = v___y_2018_;
v___y_1995_ = v_a_2025_;
v___y_1996_ = v___y_2019_;
v___y_1997_ = v___y_2020_;
v___y_1998_ = v___y_2021_;
v___y_1999_ = v___y_2022_;
v___y_2000_ = v___y_2023_;
goto v___jp_1990_;
}
}
else
{
lean_object* v_a_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2118_; 
lean_dec_ref_known(v___x_2069_, 7);
lean_del_object(v___x_2027_);
lean_dec(v_a_2025_);
lean_dec_ref(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2111_ = lean_ctor_get(v___x_2070_, 0);
v_isSharedCheck_2118_ = !lean_is_exclusive(v___x_2070_);
if (v_isSharedCheck_2118_ == 0)
{
v___x_2113_ = v___x_2070_;
v_isShared_2114_ = v_isSharedCheck_2118_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_a_2111_);
lean_dec(v___x_2070_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2118_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2116_; 
if (v_isShared_2114_ == 0)
{
v___x_2116_ = v___x_2113_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v_a_2111_);
v___x_2116_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
return v___x_2116_;
}
}
}
}
}
}
}
v___jp_2122_:
{
lean_object* v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = l_Lean_Expr_getAppFn(v_lhs_2126_);
v___x_2133_ = l_Lean_Expr_isMVar(v___x_2132_);
lean_dec_ref(v___x_2132_);
if (v___x_2133_ == 0)
{
lean_dec_ref(v_heqType_2125_);
v___y_2016_ = v_heq_2124_;
v___y_2017_ = v_lhs_2126_;
v___y_2018_ = v_rhs_2127_;
v___y_2019_ = v___y_2123_;
v___y_2020_ = v___y_2128_;
v___y_2021_ = v___y_2129_;
v___y_2022_ = v___y_2130_;
v___y_2023_ = v___y_2131_;
goto v___jp_2015_;
}
else
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v_a_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2149_; 
lean_dec_ref(v_rhs_2127_);
lean_dec_ref(v_heq_2124_);
lean_dec_ref(v___y_2123_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v___x_2134_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__35, &l_Lean_MVarId_rewrite___lam__1___closed__35_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__35);
v___x_2135_ = l_Lean_MessageData_ofExpr(v_lhs_2126_);
v___x_2136_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2134_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__37, &l_Lean_MVarId_rewrite___lam__1___closed__37_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__37);
v___x_2138_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2136_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
v___x_2139_ = l_Lean_indentExpr(v_heqType_2125_);
v___x_2140_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2138_);
lean_ctor_set(v___x_2140_, 1, v___x_2139_);
v___x_2141_ = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v___x_2140_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_);
v_a_2142_ = lean_ctor_get(v___x_2141_, 0);
v_isSharedCheck_2149_ = !lean_is_exclusive(v___x_2141_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2144_ = v___x_2141_;
v_isShared_2145_ = v_isSharedCheck_2149_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_a_2142_);
lean_dec(v___x_2141_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2149_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2147_; 
if (v_isShared_2145_ == 0)
{
v___x_2147_ = v___x_2144_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v_a_2142_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
}
}
v___jp_2150_:
{
lean_object* v___x_2157_; 
lean_inc_ref(v_heqType_2152_);
v___x_2157_ = l_Lean_Meta_matchEq_x3f(v_heqType_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
if (lean_obj_tag(v___x_2157_) == 0)
{
lean_object* v_a_2158_; 
v_a_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_a_2158_);
lean_dec_ref_known(v___x_2157_, 1);
if (lean_obj_tag(v_a_2158_) == 0)
{
lean_object* v___x_2159_; 
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
lean_inc_ref(v_heqType_2152_);
v___x_2159_ = l_Lean_Meta_isProp(v_heqType_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
if (lean_obj_tag(v___x_2159_) == 0)
{
lean_object* v_a_2160_; uint8_t v___x_2161_; 
v_a_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v___x_2159_, 1);
v___x_2161_ = lean_unbox(v_a_2160_);
lean_dec(v_a_2160_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; 
v___x_2162_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__38));
v___y_1675_ = v_heqType_2152_;
v___y_1676_ = v___y_2156_;
v___y_1677_ = v___y_2153_;
v___y_1678_ = v_heq_2151_;
v___y_1679_ = v___y_2154_;
v___y_1680_ = v___y_2155_;
v___y_1681_ = v___x_2162_;
goto v___jp_1674_;
}
else
{
lean_object* v___x_2163_; 
v___x_2163_ = ((lean_object*)(l_Lean_MVarId_rewrite___lam__1___closed__39));
v___y_1675_ = v_heqType_2152_;
v___y_1676_ = v___y_2156_;
v___y_1677_ = v___y_2153_;
v___y_1678_ = v_heq_2151_;
v___y_1679_ = v___y_2154_;
v___y_1680_ = v___y_2155_;
v___y_1681_ = v___x_2163_;
goto v___jp_1674_;
}
}
else
{
lean_object* v_a_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2171_; 
lean_dec_ref(v_heqType_2152_);
lean_dec_ref(v_heq_2151_);
v_a_2164_ = lean_ctor_get(v___x_2159_, 0);
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2159_);
if (v_isSharedCheck_2171_ == 0)
{
v___x_2166_ = v___x_2159_;
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_a_2164_);
lean_dec(v___x_2159_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2169_; 
if (v_isShared_2167_ == 0)
{
v___x_2169_ = v___x_2166_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_a_2164_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
}
else
{
lean_object* v_val_2172_; lean_object* v_snd_2173_; 
v_val_2172_ = lean_ctor_get(v_a_2158_, 0);
lean_inc(v_val_2172_);
lean_dec_ref_known(v_a_2158_, 1);
v_snd_2173_ = lean_ctor_get(v_val_2172_, 1);
lean_inc(v_snd_2173_);
if (v_symm_1668_ == 0)
{
lean_object* v_fst_2174_; lean_object* v_fst_2175_; lean_object* v_snd_2176_; 
v_fst_2174_ = lean_ctor_get(v_val_2172_, 0);
lean_inc(v_fst_2174_);
lean_dec(v_val_2172_);
v_fst_2175_ = lean_ctor_get(v_snd_2173_, 0);
lean_inc(v_fst_2175_);
v_snd_2176_ = lean_ctor_get(v_snd_2173_, 1);
lean_inc(v_snd_2176_);
lean_dec(v_snd_2173_);
v___y_2123_ = v_fst_2174_;
v_heq_2124_ = v_heq_2151_;
v_heqType_2125_ = v_heqType_2152_;
v_lhs_2126_ = v_fst_2175_;
v_rhs_2127_ = v_snd_2176_;
v___y_2128_ = v___y_2153_;
v___y_2129_ = v___y_2154_;
v___y_2130_ = v___y_2155_;
v___y_2131_ = v___y_2156_;
goto v___jp_2122_;
}
else
{
lean_object* v_fst_2177_; lean_object* v_fst_2178_; lean_object* v_snd_2179_; lean_object* v___x_2180_; 
lean_dec_ref(v_heqType_2152_);
v_fst_2177_ = lean_ctor_get(v_val_2172_, 0);
lean_inc(v_fst_2177_);
lean_dec(v_val_2172_);
v_fst_2178_ = lean_ctor_get(v_snd_2173_, 0);
lean_inc(v_fst_2178_);
v_snd_2179_ = lean_ctor_get(v_snd_2173_, 1);
lean_inc(v_snd_2179_);
lean_dec(v_snd_2173_);
v___x_2180_ = l_Lean_Meta_mkEqSymm(v_heq_2151_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
if (lean_obj_tag(v___x_2180_) == 0)
{
lean_object* v_a_2181_; lean_object* v___x_2182_; 
v_a_2181_ = lean_ctor_get(v___x_2180_, 0);
lean_inc(v_a_2181_);
lean_dec_ref_known(v___x_2180_, 1);
lean_inc(v_fst_2178_);
lean_inc(v_snd_2179_);
v___x_2182_ = l_Lean_Meta_mkEq(v_snd_2179_, v_fst_2178_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
if (lean_obj_tag(v___x_2182_) == 0)
{
lean_object* v_a_2183_; 
v_a_2183_ = lean_ctor_get(v___x_2182_, 0);
lean_inc(v_a_2183_);
lean_dec_ref_known(v___x_2182_, 1);
v___y_2123_ = v_fst_2177_;
v_heq_2124_ = v_a_2181_;
v_heqType_2125_ = v_a_2183_;
v_lhs_2126_ = v_snd_2179_;
v_rhs_2127_ = v_fst_2178_;
v___y_2128_ = v___y_2153_;
v___y_2129_ = v___y_2154_;
v___y_2130_ = v___y_2155_;
v___y_2131_ = v___y_2156_;
goto v___jp_2122_;
}
else
{
lean_object* v_a_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2191_; 
lean_dec(v_a_2181_);
lean_dec(v_snd_2179_);
lean_dec(v_fst_2178_);
lean_dec(v_fst_2177_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2184_ = lean_ctor_get(v___x_2182_, 0);
v_isSharedCheck_2191_ = !lean_is_exclusive(v___x_2182_);
if (v_isSharedCheck_2191_ == 0)
{
v___x_2186_ = v___x_2182_;
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_a_2184_);
lean_dec(v___x_2182_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v___x_2189_; 
if (v_isShared_2187_ == 0)
{
v___x_2189_ = v___x_2186_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v_a_2184_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
}
}
else
{
lean_object* v_a_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2199_; 
lean_dec(v_snd_2179_);
lean_dec(v_fst_2178_);
lean_dec(v_fst_2177_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2192_ = lean_ctor_get(v___x_2180_, 0);
v_isSharedCheck_2199_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2199_ == 0)
{
v___x_2194_ = v___x_2180_;
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_a_2192_);
lean_dec(v___x_2180_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v___x_2197_; 
if (v_isShared_2195_ == 0)
{
v___x_2197_ = v___x_2194_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_a_2192_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
return v___x_2197_;
}
}
}
}
}
}
else
{
lean_object* v_a_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2207_; 
lean_dec_ref(v_heqType_2152_);
lean_dec_ref(v_heq_2151_);
lean_del_object(v___x_1725_);
lean_dec(v_fst_1722_);
lean_del_object(v___x_1720_);
lean_dec(v_fst_1718_);
lean_del_object(v___x_1715_);
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2200_ = lean_ctor_get(v___x_2157_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2157_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2202_ = v___x_2157_;
v_isShared_2203_ = v_isSharedCheck_2207_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_a_2200_);
lean_dec(v___x_2157_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2207_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2205_; 
if (v_isShared_2203_ == 0)
{
v___x_2205_ = v___x_2202_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v_a_2200_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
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
lean_object* v_a_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2237_; 
lean_del_object(v___x_1708_);
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2230_ = lean_ctor_get(v___x_1712_, 0);
v_isSharedCheck_2237_ = !lean_is_exclusive(v___x_1712_);
if (v_isSharedCheck_2237_ == 0)
{
v___x_2232_ = v___x_1712_;
v_isShared_2233_ = v_isSharedCheck_2237_;
goto v_resetjp_2231_;
}
else
{
lean_inc(v_a_2230_);
lean_dec(v___x_1712_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2237_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v___x_2235_; 
if (v_isShared_2233_ == 0)
{
v___x_2235_ = v___x_2232_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2236_; 
v_reuseFailAlloc_2236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2236_, 0, v_a_2230_);
v___x_2235_ = v_reuseFailAlloc_2236_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
return v___x_2235_;
}
}
}
}
}
else
{
lean_object* v_a_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2246_; 
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2239_ = lean_ctor_get(v___x_1703_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___x_1703_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2241_ = v___x_1703_;
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_a_2239_);
lean_dec(v___x_1703_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v_a_2239_);
v___x_2244_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
return v___x_2244_;
}
}
}
}
else
{
lean_object* v_a_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2254_; 
lean_dec_ref(v_config_1667_);
lean_dec_ref(v_e_1666_);
lean_dec_ref(v_heq_1665_);
lean_dec(v___x_1664_);
lean_dec(v_mvarId_1663_);
v_a_2247_ = lean_ctor_get(v___x_1702_, 0);
v_isSharedCheck_2254_ = !lean_is_exclusive(v___x_1702_);
if (v_isSharedCheck_2254_ == 0)
{
v___x_2249_ = v___x_1702_;
v_isShared_2250_ = v_isSharedCheck_2254_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_a_2247_);
lean_dec(v___x_1702_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2254_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
lean_object* v___x_2252_; 
if (v_isShared_2250_ == 0)
{
v___x_2252_ = v___x_2249_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_a_2247_);
v___x_2252_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
return v___x_2252_;
}
}
}
v___jp_1674_:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1682_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__1, &l_Lean_MVarId_rewrite___lam__1___closed__1_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__1);
v___x_1683_ = lean_unsigned_to_nat(30u);
v___x_1684_ = l_Lean_inlineExpr(v___y_1678_, v___x_1683_);
v___x_1685_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1682_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = lean_obj_once(&l_Lean_MVarId_rewrite___lam__1___closed__3, &l_Lean_MVarId_rewrite___lam__1___closed__3_once, _init_l_Lean_MVarId_rewrite___lam__1___closed__3);
v___x_1687_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1685_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
lean_inc_ref(v___y_1681_);
v___x_1688_ = l_Lean_stringToMessageData(v___y_1681_);
v___x_1689_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1687_);
lean_ctor_set(v___x_1689_, 1, v___x_1688_);
v___x_1690_ = l_Lean_indentExpr(v___y_1675_);
v___x_1691_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1689_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
v___x_1692_ = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v___x_1691_, v___y_1677_, v___y_1679_, v___y_1680_, v___y_1676_);
return v___x_1692_;
}
v___jp_1693_:
{
lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1698_ = l_Array_append___redArg(v___y_1694_, v___y_1697_);
lean_dec_ref(v___y_1697_);
v___x_1699_ = lean_array_to_list(v___x_1698_);
v___x_1700_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1700_, 0, v___y_1695_);
lean_ctor_set(v___x_1700_, 1, v___y_1696_);
lean_ctor_set(v___x_1700_, 2, v___x_1699_);
v___x_1701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1700_);
return v___x_1701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___lam__1___boxed(lean_object* v_mvarId_2255_, lean_object* v___x_2256_, lean_object* v_heq_2257_, lean_object* v_e_2258_, lean_object* v_config_2259_, lean_object* v_symm_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_){
_start:
{
uint8_t v_symm_boxed_2266_; lean_object* v_res_2267_; 
v_symm_boxed_2266_ = lean_unbox(v_symm_2260_);
v_res_2267_ = l_Lean_MVarId_rewrite___lam__1(v_mvarId_2255_, v___x_2256_, v_heq_2257_, v_e_2258_, v_config_2259_, v_symm_boxed_2266_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
lean_dec(v___y_2264_);
lean_dec_ref(v___y_2263_);
lean_dec(v___y_2262_);
lean_dec_ref(v___y_2261_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite(lean_object* v_mvarId_2271_, lean_object* v_e_2272_, lean_object* v_heq_2273_, uint8_t v_symm_2274_, lean_object* v_config_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_){
_start:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___f_2283_; lean_object* v___x_2284_; 
v___x_2281_ = ((lean_object*)(l_Lean_MVarId_rewrite___closed__1));
v___x_2282_ = lean_box(v_symm_2274_);
lean_inc(v_mvarId_2271_);
v___f_2283_ = lean_alloc_closure((void*)(l_Lean_MVarId_rewrite___lam__1___boxed), 11, 6);
lean_closure_set(v___f_2283_, 0, v_mvarId_2271_);
lean_closure_set(v___f_2283_, 1, v___x_2281_);
lean_closure_set(v___f_2283_, 2, v_heq_2273_);
lean_closure_set(v___f_2283_, 3, v_e_2272_);
lean_closure_set(v___f_2283_, 4, v_config_2275_);
lean_closure_set(v___f_2283_, 5, v___x_2282_);
v___x_2284_ = l_Lean_MVarId_withContext___at___00Lean_MVarId_rewrite_spec__8___redArg(v_mvarId_2271_, v___f_2283_, v_a_2276_, v_a_2277_, v_a_2278_, v_a_2279_);
return v___x_2284_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rewrite___boxed(lean_object* v_mvarId_2285_, lean_object* v_e_2286_, lean_object* v_heq_2287_, lean_object* v_symm_2288_, lean_object* v_config_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_){
_start:
{
uint8_t v_symm_boxed_2295_; lean_object* v_res_2296_; 
v_symm_boxed_2295_ = lean_unbox(v_symm_2288_);
v_res_2296_ = l_Lean_MVarId_rewrite(v_mvarId_2285_, v_e_2286_, v_heq_2287_, v_symm_boxed_2295_, v_config_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_);
lean_dec(v_a_2293_);
lean_dec_ref(v_a_2292_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
return v_res_2296_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0(lean_object* v_mvarId_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___redArg(v_mvarId_2297_, v___y_2299_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0___boxed(lean_object* v_mvarId_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
lean_object* v_res_2310_; 
v_res_2310_ = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0(v_mvarId_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_);
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec(v_mvarId_2304_);
return v_res_2310_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2(lean_object* v_00_u03b1_2311_, lean_object* v_msg_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v___x_2318_; 
v___x_2318_ = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___redArg(v_msg_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2___boxed(lean_object* v_00_u03b1_2319_, lean_object* v_msg_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
lean_object* v_res_2326_; 
v_res_2326_ = l_Lean_throwError___at___00Lean_MVarId_rewrite_spec__2(v_00_u03b1_2319_, v_msg_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_);
lean_dec(v___y_2324_);
lean_dec_ref(v___y_2323_);
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
return v_res_2326_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0(lean_object* v_00_u03b2_2327_, lean_object* v_x_2328_, lean_object* v_x_2329_){
_start:
{
uint8_t v___x_2330_; 
v___x_2330_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___redArg(v_x_2328_, v_x_2329_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2331_, lean_object* v_x_2332_, lean_object* v_x_2333_){
_start:
{
uint8_t v_res_2334_; lean_object* v_r_2335_; 
v_res_2334_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0(v_00_u03b2_2331_, v_x_2332_, v_x_2333_);
lean_dec(v_x_2333_);
lean_dec_ref(v_x_2332_);
v_r_2335_ = lean_box(v_res_2334_);
return v_r_2335_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4(lean_object* v_00_u03b2_2336_, lean_object* v_x_2337_, size_t v_x_2338_, lean_object* v_x_2339_){
_start:
{
uint8_t v___x_2340_; 
v___x_2340_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___redArg(v_x_2337_, v_x_2338_, v_x_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b2_2341_, lean_object* v_x_2342_, lean_object* v_x_2343_, lean_object* v_x_2344_){
_start:
{
size_t v_x_19546__boxed_2345_; uint8_t v_res_2346_; lean_object* v_r_2347_; 
v_x_19546__boxed_2345_ = lean_unbox_usize(v_x_2343_);
lean_dec(v_x_2343_);
v_res_2346_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4(v_00_u03b2_2341_, v_x_2342_, v_x_19546__boxed_2345_, v_x_2344_);
lean_dec(v_x_2344_);
lean_dec_ref(v_x_2342_);
v_r_2347_ = lean_box(v_res_2346_);
return v_r_2347_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10(lean_object* v_00_u03b2_2348_, lean_object* v_keys_2349_, lean_object* v_vals_2350_, lean_object* v_heq_2351_, lean_object* v_i_2352_, lean_object* v_k_2353_){
_start:
{
uint8_t v___x_2354_; 
v___x_2354_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___redArg(v_keys_2349_, v_i_2352_, v_k_2353_);
return v___x_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10___boxed(lean_object* v_00_u03b2_2355_, lean_object* v_keys_2356_, lean_object* v_vals_2357_, lean_object* v_heq_2358_, lean_object* v_i_2359_, lean_object* v_k_2360_){
_start:
{
uint8_t v_res_2361_; lean_object* v_r_2362_; 
v_res_2361_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_rewrite_spec__0_spec__0_spec__4_spec__10(v_00_u03b2_2355_, v_keys_2356_, v_vals_2357_, v_heq_2358_, v_i_2359_, v_k_2360_);
lean_dec(v_k_2360_);
lean_dec_ref(v_vals_2357_);
lean_dec_ref(v_keys_2356_);
v_r_2362_ = lean_box(v_res_2361_);
return v_r_2362_;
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
