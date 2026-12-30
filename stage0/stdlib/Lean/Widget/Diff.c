// Lean compiler output
// Module: Lean.Widget.Diff
// Imports: public import Lean.Widget.InteractiveGoal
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
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_MetavarContext_findDecl_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_LocalContext_sanitizeNames(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushBindingBody(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_SubExpr_Pos_pushNaryArg(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushNthBindingDomain(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_getFVarFromUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushNthBindingBody(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getForallBinderNames(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_SubExpr_Pos_pushBindingDomain(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushProj(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_SubExpr_Pos_root;
lean_object* l_Lean_Widget_SubexprInfo_withDiffTag(uint8_t, lean_object*);
lean_object* l_Lean_Expr_mvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarIdSet_ofArray(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_toString(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_instToStringString___lam__0___boxed(lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "showTacticDiff"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(169, 112, 244, 47, 27, 57, 231, 91)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "When true, interactive goals for tactics will be decorated with diffing information. "};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Widget"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(238, 115, 46, 200, 151, 151, 185, 65)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Diff"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(236, 91, 159, 25, 73, 43, 233, 107)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(109, 1, 7, 240, 141, 39, 57, 92)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(216, 146, 105, 179, 45, 202, 141, 145)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(68, 86, 104, 123, 239, 160, 152, 136)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__15_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 44, 177, 75, 219, 90, 236, 185)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__15_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__15_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_showTacticDiff;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "change"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "delete"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__1_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "insert"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__2 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiffTag___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiffTag___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiffTag___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiffTag = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiffTag___closed__0_value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__0_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__0_value)} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__1_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__5, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__1_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__1_value)} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__2 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__2_value;
LEAN_EXPORT const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___closed__2_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__0_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__1_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__2_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__3_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__4_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__5 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__5_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__6_value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__0_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__1_value)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__7 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__7_value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__7_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__2_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__3_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__4_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__5_value)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__8 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__8_value;
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__8_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__6_value)}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__9 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "before: "};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nafter: "};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__0_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__1_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__1_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__0_value)} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__2 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__2_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__3 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__3_value;
static const lean_closure_object l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__2_value),((lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__3_value)} };
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__4 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__4_value;
LEAN_EXPORT const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___closed__4_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "should not happen"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "internal error: empty fvar list!"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Unknown goal "};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__1 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__1_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Failed to find decl for "};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__3 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__3_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__5 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__5_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unknown goal "};
static const lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(lean_object*, uint8_t, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(uint8_t, lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_diffInteractiveGoals(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_diffInteractiveGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_59_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_));
v___x_60_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_));
v___x_61_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__15_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(v___x_59_, v___x_60_, v___x_61_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4____boxed(lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_();
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl(uint8_t v_x_66_){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = lean_box(v_x_66_);
v___x_68_ = lean_obj_tag_nat(v___x_67_);
lean_dec(v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl___boxed(lean_object* v_x_69_){
_start:
{
uint8_t v_x_4__boxed_70_; lean_object* v_res_71_; 
v_x_4__boxed_70_ = lean_unbox(v_x_69_);
v_res_71_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl(v_x_4__boxed_70_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg(lean_object* v_k_72_){
_start:
{
lean_inc(v_k_72_);
return v_k_72_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg___boxed(lean_object* v_k_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg(v_k_73_);
lean_dec(v_k_73_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim(lean_object* v_motive_75_, lean_object* v_ctorIdx_76_, uint8_t v_t_77_, lean_object* v_h_78_, lean_object* v_k_79_){
_start:
{
lean_inc(v_k_79_);
return v_k_79_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___boxed(lean_object* v_motive_80_, lean_object* v_ctorIdx_81_, lean_object* v_t_82_, lean_object* v_h_83_, lean_object* v_k_84_){
_start:
{
uint8_t v_t_boxed_85_; lean_object* v_res_86_; 
v_t_boxed_85_ = lean_unbox(v_t_82_);
v_res_86_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim(v_motive_80_, v_ctorIdx_81_, v_t_boxed_85_, v_h_83_, v_k_84_);
lean_dec(v_k_84_);
lean_dec(v_ctorIdx_81_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg(lean_object* v_change_87_){
_start:
{
lean_inc(v_change_87_);
return v_change_87_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg___boxed(lean_object* v_change_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg(v_change_88_);
lean_dec(v_change_88_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim(lean_object* v_motive_90_, uint8_t v_t_91_, lean_object* v_h_92_, lean_object* v_change_93_){
_start:
{
lean_inc(v_change_93_);
return v_change_93_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___boxed(lean_object* v_motive_94_, lean_object* v_t_95_, lean_object* v_h_96_, lean_object* v_change_97_){
_start:
{
uint8_t v_t_boxed_98_; lean_object* v_res_99_; 
v_t_boxed_98_ = lean_unbox(v_t_95_);
v_res_99_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim(v_motive_94_, v_t_boxed_98_, v_h_96_, v_change_97_);
lean_dec(v_change_97_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg(lean_object* v_delete_100_){
_start:
{
lean_inc(v_delete_100_);
return v_delete_100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg___boxed(lean_object* v_delete_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg(v_delete_101_);
lean_dec(v_delete_101_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim(lean_object* v_motive_103_, uint8_t v_t_104_, lean_object* v_h_105_, lean_object* v_delete_106_){
_start:
{
lean_inc(v_delete_106_);
return v_delete_106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___boxed(lean_object* v_motive_107_, lean_object* v_t_108_, lean_object* v_h_109_, lean_object* v_delete_110_){
_start:
{
uint8_t v_t_boxed_111_; lean_object* v_res_112_; 
v_t_boxed_111_ = lean_unbox(v_t_108_);
v_res_112_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim(v_motive_107_, v_t_boxed_111_, v_h_109_, v_delete_110_);
lean_dec(v_delete_110_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg(lean_object* v_insert_113_){
_start:
{
lean_inc(v_insert_113_);
return v_insert_113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg___boxed(lean_object* v_insert_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg(v_insert_114_);
lean_dec(v_insert_114_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim(lean_object* v_motive_116_, uint8_t v_t_117_, lean_object* v_h_118_, lean_object* v_insert_119_){
_start:
{
lean_inc(v_insert_119_);
return v_insert_119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___boxed(lean_object* v_motive_120_, lean_object* v_t_121_, lean_object* v_h_122_, lean_object* v_insert_123_){
_start:
{
uint8_t v_t_boxed_124_; lean_object* v_res_125_; 
v_t_boxed_124_ = lean_unbox(v_t_121_);
v_res_125_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim(v_motive_120_, v_t_boxed_124_, v_h_122_, v_insert_123_);
lean_dec(v_insert_123_);
return v_res_125_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(uint8_t v_x_126_, uint8_t v_x_127_){
_start:
{
if (v_x_126_ == 0)
{
switch(v_x_127_)
{
case 0:
{
uint8_t v___x_128_; 
v___x_128_ = 1;
return v___x_128_;
}
case 1:
{
uint8_t v___x_129_; 
v___x_129_ = 3;
return v___x_129_;
}
case 2:
{
uint8_t v___x_130_; 
v___x_130_ = 5;
return v___x_130_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
switch(v_x_127_)
{
case 0:
{
uint8_t v___x_131_; 
v___x_131_ = 0;
return v___x_131_;
}
case 1:
{
uint8_t v___x_132_; 
v___x_132_ = 2;
return v___x_132_;
}
case 2:
{
uint8_t v___x_133_; 
v___x_133_ = 4;
return v___x_133_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag___boxed(lean_object* v_x_134_, lean_object* v_x_135_){
_start:
{
uint8_t v_x_49__boxed_136_; uint8_t v_x_50__boxed_137_; uint8_t v_res_138_; lean_object* v_r_139_; 
v_x_49__boxed_136_ = lean_unbox(v_x_134_);
v_x_50__boxed_137_ = lean_unbox(v_x_135_);
v_res_138_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(v_x_49__boxed_136_, v_x_50__boxed_137_);
v_r_139_ = lean_box(v_res_138_);
return v_r_139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(uint8_t v_x_143_){
_start:
{
switch(v_x_143_)
{
case 0:
{
lean_object* v___x_144_; 
v___x_144_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__0));
return v___x_144_;
}
case 1:
{
lean_object* v___x_145_; 
v___x_145_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__1));
return v___x_145_;
}
case 2:
{
lean_object* v___x_146_; 
v___x_146_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__2));
return v___x_146_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___boxed(lean_object* v_x_147_){
_start:
{
uint8_t v_x_31__boxed_148_; lean_object* v_res_149_; 
v_x_31__boxed_148_ = lean_unbox(v_x_147_);
v_res_149_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(v_x_31__boxed_148_);
return v_res_149_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0(lean_object* v_x_155_, lean_object* v_y_156_){
_start:
{
uint8_t v___x_157_; 
v___x_157_ = lean_nat_dec_lt(v_x_155_, v_y_156_);
if (v___x_157_ == 0)
{
uint8_t v___x_158_; 
v___x_158_ = lean_nat_dec_eq(v_x_155_, v_y_156_);
if (v___x_158_ == 0)
{
uint8_t v___x_159_; 
v___x_159_ = 2;
return v___x_159_;
}
else
{
uint8_t v___x_160_; 
v___x_160_ = 1;
return v___x_160_;
}
}
else
{
uint8_t v___x_161_; 
v___x_161_ = 0;
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0___boxed(lean_object* v_x_162_, lean_object* v_y_163_){
_start:
{
uint8_t v_res_164_; lean_object* v_r_165_; 
v_res_164_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0(v_x_162_, v_y_163_);
lean_dec(v_y_163_);
lean_dec(v_x_162_);
v_r_165_ = lean_box(v_res_164_);
return v_r_165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1(uint8_t v_b_u2082_166_, lean_object* v_x_167_){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_168_ = lean_box(v_b_u2082_166_);
v___x_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1___boxed(lean_object* v_b_u2082_170_, lean_object* v_x_171_){
_start:
{
uint8_t v_b_u2082_boxed_172_; lean_object* v_res_173_; 
v_b_u2082_boxed_172_ = lean_unbox(v_b_u2082_170_);
v_res_173_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1(v_b_u2082_boxed_172_, v_x_171_);
lean_dec(v_x_171_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2(lean_object* v___f_174_, lean_object* v_t_175_, lean_object* v_a_176_, uint8_t v_b_u2082_177_){
_start:
{
lean_object* v___x_178_; lean_object* v___f_179_; lean_object* v___x_180_; 
v___x_178_ = lean_box(v_b_u2082_177_);
v___f_179_ = lean_alloc_closure((void*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1___boxed), 2, 1);
lean_closure_set(v___f_179_, 0, v___x_178_);
v___x_180_ = l_Std_DTreeMap_Internal_Impl_Const_alter___redArg(v___f_174_, v_a_176_, v___f_179_, v_t_175_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2___boxed(lean_object* v___f_181_, lean_object* v_t_182_, lean_object* v_a_183_, lean_object* v_b_u2082_184_){
_start:
{
uint8_t v_b_u2082_boxed_185_; lean_object* v_res_186_; 
v_b_u2082_boxed_185_ = lean_unbox(v_b_u2082_184_);
v_res_186_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2(v___f_181_, v_t_182_, v_a_183_, v_b_u2082_boxed_185_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__5(lean_object* v___f_187_, lean_object* v___f_188_, lean_object* v_a_189_, lean_object* v_b_190_){
_start:
{
lean_object* v_changesBefore_191_; lean_object* v_changesAfter_192_; lean_object* v_changesBefore_193_; lean_object* v_changesAfter_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_203_; 
v_changesBefore_191_ = lean_ctor_get(v_a_189_, 0);
lean_inc(v_changesBefore_191_);
v_changesAfter_192_ = lean_ctor_get(v_a_189_, 1);
lean_inc(v_changesAfter_192_);
lean_dec_ref(v_a_189_);
v_changesBefore_193_ = lean_ctor_get(v_b_190_, 0);
v_changesAfter_194_ = lean_ctor_get(v_b_190_, 1);
v_isSharedCheck_203_ = !lean_is_exclusive(v_b_190_);
if (v_isSharedCheck_203_ == 0)
{
v___x_196_ = v_b_190_;
v_isShared_197_ = v_isSharedCheck_203_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_changesAfter_194_);
lean_inc(v_changesBefore_193_);
lean_dec(v_b_190_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_203_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_201_; 
v___x_198_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_187_, v_changesBefore_191_, v_changesBefore_193_);
v___x_199_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_188_, v_changesAfter_192_, v_changesAfter_194_);
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 1, v___x_199_);
lean_ctor_set(v___x_196_, 0, v___x_198_);
v___x_201_ = v___x_196_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0(lean_object* v_x_213_){
_start:
{
lean_object* v_fst_214_; lean_object* v_snd_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v_fst_214_ = lean_ctor_get(v_x_213_, 0);
v_snd_215_ = lean_ctor_get(v_x_213_, 1);
v___x_216_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__0));
v___x_217_ = l_Lean_SubExpr_Pos_toString(v_fst_214_);
v___x_218_ = lean_string_append(v___x_216_, v___x_217_);
lean_dec_ref(v___x_217_);
v___x_219_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__1));
v___x_220_ = lean_string_append(v___x_218_, v___x_219_);
v___x_221_ = lean_unbox(v_snd_215_);
v___x_222_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(v___x_221_);
v___x_223_ = lean_string_append(v___x_220_, v___x_222_);
lean_dec_ref(v___x_222_);
v___x_224_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__2));
v___x_225_ = lean_string_append(v___x_223_, v___x_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___boxed(lean_object* v_x_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0(v_x_226_);
lean_dec_ref(v_x_226_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1(lean_object* v_x1_228_, uint8_t v_x2_229_, lean_object* v_x3_230_){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = lean_box(v_x2_229_);
v___x_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_232_, 0, v_x1_228_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
v___x_233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v_x3_230_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1___boxed(lean_object* v_x1_234_, lean_object* v_x2_235_, lean_object* v_x3_236_){
_start:
{
uint8_t v_x2_245__boxed_237_; lean_object* v_res_238_; 
v_x2_245__boxed_237_ = lean_unbox(v_x2_235_);
v_res_238_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1(v_x1_234_, v_x2_245__boxed_237_, v_x3_236_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2(lean_object* v___f_258_, lean_object* v___f_259_, lean_object* v_p_260_){
_start:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_261_ = lean_box(0);
v___x_262_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__9));
v___x_263_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_262_, v___f_258_, v___x_261_, v_p_260_);
v___x_264_ = l_List_mapTR_loop___redArg(v___f_259_, v___x_263_, v___x_261_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3(lean_object* v_f_267_, lean_object* v___f_268_, lean_object* v_x_269_){
_start:
{
lean_object* v_changesBefore_270_; lean_object* v_changesAfter_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v_changesBefore_270_ = lean_ctor_get(v_x_269_, 0);
lean_inc(v_changesBefore_270_);
v_changesAfter_271_ = lean_ctor_get(v_x_269_, 1);
lean_inc(v_changesAfter_271_);
lean_dec_ref(v_x_269_);
v___x_272_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__0));
lean_inc_ref(v_f_267_);
v___x_273_ = lean_apply_1(v_f_267_, v_changesBefore_270_);
lean_inc_ref(v___f_268_);
v___x_274_ = l_List_toString___redArg(v___f_268_, v___x_273_);
v___x_275_ = lean_string_append(v___x_272_, v___x_274_);
lean_dec_ref(v___x_274_);
v___x_276_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__1));
v___x_277_ = lean_string_append(v___x_275_, v___x_276_);
v___x_278_ = lean_apply_1(v_f_267_, v_changesAfter_271_);
v___x_279_ = l_List_toString___redArg(v___f_268_, v___x_278_);
v___x_280_ = lean_string_append(v___x_277_, v___x_279_);
lean_dec_ref(v___x_279_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(lean_object* v_k_291_, lean_object* v_v_292_, lean_object* v_t_293_){
_start:
{
if (!lean_is_scalar(v_t_293_))
{
lean_object* v_size_294_; lean_object* v_k_295_; lean_object* v_v_296_; lean_object* v_l_297_; lean_object* v_r_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_561_; 
v_size_294_ = lean_ctor_get(v_t_293_, 0);
v_k_295_ = lean_ctor_get(v_t_293_, 1);
v_v_296_ = lean_ctor_get(v_t_293_, 2);
v_l_297_ = lean_ctor_get(v_t_293_, 3);
v_r_298_ = lean_ctor_get(v_t_293_, 4);
v_isSharedCheck_561_ = !lean_is_exclusive(v_t_293_);
if (v_isSharedCheck_561_ == 0)
{
v___x_300_ = v_t_293_;
v_isShared_301_ = v_isSharedCheck_561_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_r_298_);
lean_inc(v_l_297_);
lean_inc(v_v_296_);
lean_inc(v_k_295_);
lean_inc(v_size_294_);
lean_dec(v_t_293_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_561_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
uint8_t v___x_302_; 
v___x_302_ = lean_nat_dec_lt(v_k_291_, v_k_295_);
if (v___x_302_ == 0)
{
uint8_t v___x_303_; 
v___x_303_ = lean_nat_dec_eq(v_k_291_, v_k_295_);
if (v___x_303_ == 0)
{
lean_object* v_impl_304_; lean_object* v___x_305_; 
lean_dec(v_size_294_);
v_impl_304_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_k_291_, v_v_292_, v_r_298_);
v___x_305_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_297_))
{
lean_object* v_size_306_; lean_object* v_size_307_; lean_object* v_k_308_; lean_object* v_v_309_; lean_object* v_l_310_; lean_object* v_r_311_; lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; 
v_size_306_ = lean_ctor_get(v_l_297_, 0);
v_size_307_ = lean_ctor_get(v_impl_304_, 0);
v_k_308_ = lean_ctor_get(v_impl_304_, 1);
v_v_309_ = lean_ctor_get(v_impl_304_, 2);
v_l_310_ = lean_ctor_get(v_impl_304_, 3);
lean_inc(v_l_310_);
v_r_311_ = lean_ctor_get(v_impl_304_, 4);
v___x_312_ = lean_unsigned_to_nat(3u);
v___x_313_ = lean_nat_mul(v___x_312_, v_size_306_);
v___x_314_ = lean_nat_dec_lt(v___x_313_, v_size_307_);
lean_dec(v___x_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
lean_dec(v_l_310_);
v___x_315_ = lean_nat_add(v___x_305_, v_size_306_);
v___x_316_ = lean_nat_add(v___x_315_, v_size_307_);
lean_dec(v___x_315_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_impl_304_);
lean_ctor_set(v___x_300_, 0, v___x_316_);
v___x_318_ = v___x_300_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_316_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_319_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_319_, 3, v_l_297_);
lean_ctor_set(v_reuseFailAlloc_319_, 4, v_impl_304_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
else
{
lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_374_; 
lean_inc(v_r_311_);
lean_inc(v_v_309_);
lean_inc(v_k_308_);
lean_inc(v_size_307_);
v_isSharedCheck_374_ = !lean_is_exclusive(v_impl_304_);
if (v_isSharedCheck_374_ == 0)
{
lean_object* v_unused_375_; lean_object* v_unused_376_; lean_object* v_unused_377_; lean_object* v_unused_378_; lean_object* v_unused_379_; 
v_unused_375_ = lean_ctor_get(v_impl_304_, 4);
lean_dec(v_unused_375_);
v_unused_376_ = lean_ctor_get(v_impl_304_, 3);
lean_dec(v_unused_376_);
v_unused_377_ = lean_ctor_get(v_impl_304_, 2);
lean_dec(v_unused_377_);
v_unused_378_ = lean_ctor_get(v_impl_304_, 1);
lean_dec(v_unused_378_);
v_unused_379_ = lean_ctor_get(v_impl_304_, 0);
lean_dec(v_unused_379_);
v___x_321_ = v_impl_304_;
v_isShared_322_ = v_isSharedCheck_374_;
goto v_resetjp_320_;
}
else
{
lean_dec(v_impl_304_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_374_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v_size_323_; lean_object* v_k_324_; lean_object* v_v_325_; lean_object* v_l_326_; lean_object* v_r_327_; lean_object* v_size_328_; lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v___x_331_; 
v_size_323_ = lean_ctor_get(v_l_310_, 0);
v_k_324_ = lean_ctor_get(v_l_310_, 1);
v_v_325_ = lean_ctor_get(v_l_310_, 2);
v_l_326_ = lean_ctor_get(v_l_310_, 3);
v_r_327_ = lean_ctor_get(v_l_310_, 4);
v_size_328_ = lean_ctor_get(v_r_311_, 0);
v___x_329_ = lean_unsigned_to_nat(2u);
v___x_330_ = lean_nat_mul(v___x_329_, v_size_328_);
v___x_331_ = lean_nat_dec_lt(v_size_323_, v___x_330_);
lean_dec(v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_359_; 
lean_inc(v_r_327_);
lean_inc(v_l_326_);
lean_inc(v_v_325_);
lean_inc(v_k_324_);
v_isSharedCheck_359_ = !lean_is_exclusive(v_l_310_);
if (v_isSharedCheck_359_ == 0)
{
lean_object* v_unused_360_; lean_object* v_unused_361_; lean_object* v_unused_362_; lean_object* v_unused_363_; lean_object* v_unused_364_; 
v_unused_360_ = lean_ctor_get(v_l_310_, 4);
lean_dec(v_unused_360_);
v_unused_361_ = lean_ctor_get(v_l_310_, 3);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_l_310_, 2);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_l_310_, 1);
lean_dec(v_unused_363_);
v_unused_364_ = lean_ctor_get(v_l_310_, 0);
lean_dec(v_unused_364_);
v___x_333_ = v_l_310_;
v_isShared_334_ = v_isSharedCheck_359_;
goto v_resetjp_332_;
}
else
{
lean_dec(v_l_310_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_359_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v___y_349_; 
v___x_335_ = lean_nat_add(v___x_305_, v_size_306_);
v___x_336_ = lean_nat_add(v___x_335_, v_size_307_);
lean_dec(v_size_307_);
if (!lean_is_scalar(v_l_326_))
{
lean_object* v_size_357_; 
v_size_357_ = lean_ctor_get(v_l_326_, 0);
lean_inc(v_size_357_);
v___y_349_ = v_size_357_;
goto v___jp_348_;
}
else
{
lean_object* v___x_358_; 
v___x_358_ = lean_unsigned_to_nat(0u);
v___y_349_ = v___x_358_;
goto v___jp_348_;
}
v___jp_337_:
{
lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_341_ = lean_nat_add(v___y_339_, v___y_340_);
lean_dec(v___y_340_);
lean_dec(v___y_339_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 4, v_r_311_);
lean_ctor_set(v___x_333_, 3, v_r_327_);
lean_ctor_set(v___x_333_, 2, v_v_309_);
lean_ctor_set(v___x_333_, 1, v_k_308_);
lean_ctor_set(v___x_333_, 0, v___x_341_);
v___x_343_ = v___x_333_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_k_308_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v_v_309_);
lean_ctor_set(v_reuseFailAlloc_347_, 3, v_r_327_);
lean_ctor_set(v_reuseFailAlloc_347_, 4, v_r_311_);
v___x_343_ = v_reuseFailAlloc_347_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
lean_object* v___x_345_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v___x_343_);
lean_ctor_set(v___x_321_, 3, v___y_338_);
lean_ctor_set(v___x_321_, 2, v_v_325_);
lean_ctor_set(v___x_321_, 1, v_k_324_);
lean_ctor_set(v___x_321_, 0, v___x_336_);
v___x_345_ = v___x_321_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_336_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_k_324_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_v_325_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v___y_338_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v___x_343_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
}
v___jp_348_:
{
lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_350_ = lean_nat_add(v___x_335_, v___y_349_);
lean_dec(v___y_349_);
lean_dec(v___x_335_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_l_326_);
lean_ctor_set(v___x_300_, 0, v___x_350_);
v___x_352_ = v___x_300_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_356_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_356_, 3, v_l_297_);
lean_ctor_set(v_reuseFailAlloc_356_, 4, v_l_326_);
v___x_352_ = v_reuseFailAlloc_356_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_353_; 
v___x_353_ = lean_nat_add(v___x_305_, v_size_328_);
if (!lean_is_scalar(v_r_327_))
{
lean_object* v_size_354_; 
v_size_354_ = lean_ctor_get(v_r_327_, 0);
lean_inc(v_size_354_);
v___y_338_ = v___x_352_;
v___y_339_ = v___x_353_;
v___y_340_ = v_size_354_;
goto v___jp_337_;
}
else
{
lean_object* v___x_355_; 
v___x_355_ = lean_unsigned_to_nat(0u);
v___y_338_ = v___x_352_;
v___y_339_ = v___x_353_;
v___y_340_ = v___x_355_;
goto v___jp_337_;
}
}
}
}
}
else
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_369_; 
v___x_365_ = lean_nat_add(v___x_305_, v_size_306_);
v___x_366_ = lean_nat_add(v___x_365_, v_size_307_);
lean_dec(v_size_307_);
v___x_367_ = lean_nat_add(v___x_365_, v_size_323_);
lean_dec(v___x_365_);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v_l_310_);
lean_ctor_set(v___x_321_, 3, v_l_297_);
lean_ctor_set(v___x_321_, 2, v_v_296_);
lean_ctor_set(v___x_321_, 1, v_k_295_);
lean_ctor_set(v___x_321_, 0, v___x_367_);
v___x_369_ = v___x_321_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_367_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_373_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_373_, 3, v_l_297_);
lean_ctor_set(v_reuseFailAlloc_373_, 4, v_l_310_);
v___x_369_ = v_reuseFailAlloc_373_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_371_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_r_311_);
lean_ctor_set(v___x_300_, 3, v___x_369_);
lean_ctor_set(v___x_300_, 2, v_v_309_);
lean_ctor_set(v___x_300_, 1, v_k_308_);
lean_ctor_set(v___x_300_, 0, v___x_366_);
v___x_371_ = v___x_300_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v_k_308_);
lean_ctor_set(v_reuseFailAlloc_372_, 2, v_v_309_);
lean_ctor_set(v_reuseFailAlloc_372_, 3, v___x_369_);
lean_ctor_set(v_reuseFailAlloc_372_, 4, v_r_311_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
}
}
}
else
{
lean_object* v_l_380_; 
v_l_380_ = lean_ctor_get(v_impl_304_, 3);
lean_inc(v_l_380_);
if (!lean_is_scalar(v_l_380_))
{
lean_object* v_r_381_; lean_object* v_k_382_; lean_object* v_v_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_406_; 
v_r_381_ = lean_ctor_get(v_impl_304_, 4);
v_k_382_ = lean_ctor_get(v_impl_304_, 1);
v_v_383_ = lean_ctor_get(v_impl_304_, 2);
v_isSharedCheck_406_ = !lean_is_exclusive(v_impl_304_);
if (v_isSharedCheck_406_ == 0)
{
lean_object* v_unused_407_; lean_object* v_unused_408_; 
v_unused_407_ = lean_ctor_get(v_impl_304_, 3);
lean_dec(v_unused_407_);
v_unused_408_ = lean_ctor_get(v_impl_304_, 0);
lean_dec(v_unused_408_);
v___x_385_ = v_impl_304_;
v_isShared_386_ = v_isSharedCheck_406_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_r_381_);
lean_inc(v_v_383_);
lean_inc(v_k_382_);
lean_dec(v_impl_304_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_406_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v_k_387_; lean_object* v_v_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_402_; 
v_k_387_ = lean_ctor_get(v_l_380_, 1);
v_v_388_ = lean_ctor_get(v_l_380_, 2);
v_isSharedCheck_402_ = !lean_is_exclusive(v_l_380_);
if (v_isSharedCheck_402_ == 0)
{
lean_object* v_unused_403_; lean_object* v_unused_404_; lean_object* v_unused_405_; 
v_unused_403_ = lean_ctor_get(v_l_380_, 4);
lean_dec(v_unused_403_);
v_unused_404_ = lean_ctor_get(v_l_380_, 3);
lean_dec(v_unused_404_);
v_unused_405_ = lean_ctor_get(v_l_380_, 0);
lean_dec(v_unused_405_);
v___x_390_ = v_l_380_;
v_isShared_391_ = v_isSharedCheck_402_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_v_388_);
lean_inc(v_k_387_);
lean_dec(v_l_380_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_402_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; lean_object* v___x_394_; 
v___x_392_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_381_, 2);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 4, v_r_381_);
lean_ctor_set(v___x_390_, 3, v_r_381_);
lean_ctor_set(v___x_390_, 2, v_v_296_);
lean_ctor_set(v___x_390_, 1, v_k_295_);
lean_ctor_set(v___x_390_, 0, v___x_305_);
v___x_394_ = v___x_390_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_401_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_401_, 3, v_r_381_);
lean_ctor_set(v_reuseFailAlloc_401_, 4, v_r_381_);
v___x_394_ = v_reuseFailAlloc_401_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v___x_396_; 
lean_inc(v_r_381_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 3, v_r_381_);
lean_ctor_set(v___x_385_, 0, v___x_305_);
v___x_396_ = v___x_385_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_k_382_);
lean_ctor_set(v_reuseFailAlloc_400_, 2, v_v_383_);
lean_ctor_set(v_reuseFailAlloc_400_, 3, v_r_381_);
lean_ctor_set(v_reuseFailAlloc_400_, 4, v_r_381_);
v___x_396_ = v_reuseFailAlloc_400_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_398_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v___x_396_);
lean_ctor_set(v___x_300_, 3, v___x_394_);
lean_ctor_set(v___x_300_, 2, v_v_388_);
lean_ctor_set(v___x_300_, 1, v_k_387_);
lean_ctor_set(v___x_300_, 0, v___x_392_);
v___x_398_ = v___x_300_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_392_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_k_387_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v_v_388_);
lean_ctor_set(v_reuseFailAlloc_399_, 3, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_399_, 4, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
}
}
else
{
lean_object* v_r_409_; 
v_r_409_ = lean_ctor_get(v_impl_304_, 4);
lean_inc(v_r_409_);
if (!lean_is_scalar(v_r_409_))
{
lean_object* v_k_410_; lean_object* v_v_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_422_; 
v_k_410_ = lean_ctor_get(v_impl_304_, 1);
v_v_411_ = lean_ctor_get(v_impl_304_, 2);
v_isSharedCheck_422_ = !lean_is_exclusive(v_impl_304_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; lean_object* v_unused_424_; lean_object* v_unused_425_; 
v_unused_423_ = lean_ctor_get(v_impl_304_, 4);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v_impl_304_, 3);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v_impl_304_, 0);
lean_dec(v_unused_425_);
v___x_413_ = v_impl_304_;
v_isShared_414_ = v_isSharedCheck_422_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_v_411_);
lean_inc(v_k_410_);
lean_dec(v_impl_304_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_422_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_415_; lean_object* v___x_417_; 
v___x_415_ = lean_unsigned_to_nat(3u);
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 4, v_l_380_);
lean_ctor_set(v___x_413_, 2, v_v_296_);
lean_ctor_set(v___x_413_, 1, v_k_295_);
lean_ctor_set(v___x_413_, 0, v___x_305_);
v___x_417_ = v___x_413_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_421_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_421_, 3, v_l_380_);
lean_ctor_set(v_reuseFailAlloc_421_, 4, v_l_380_);
v___x_417_ = v_reuseFailAlloc_421_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_419_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_r_409_);
lean_ctor_set(v___x_300_, 3, v___x_417_);
lean_ctor_set(v___x_300_, 2, v_v_411_);
lean_ctor_set(v___x_300_, 1, v_k_410_);
lean_ctor_set(v___x_300_, 0, v___x_415_);
v___x_419_ = v___x_300_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_415_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_k_410_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_v_411_);
lean_ctor_set(v_reuseFailAlloc_420_, 3, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_420_, 4, v_r_409_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
}
}
else
{
lean_object* v___x_426_; lean_object* v___x_428_; 
v___x_426_ = lean_unsigned_to_nat(2u);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_impl_304_);
lean_ctor_set(v___x_300_, 3, v_r_409_);
lean_ctor_set(v___x_300_, 0, v___x_426_);
v___x_428_ = v___x_300_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_426_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v_r_409_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_impl_304_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
}
else
{
lean_object* v___x_431_; 
lean_dec(v_v_296_);
lean_dec(v_k_295_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 2, v_v_292_);
lean_ctor_set(v___x_300_, 1, v_k_291_);
v___x_431_ = v___x_300_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_size_294_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_k_291_);
lean_ctor_set(v_reuseFailAlloc_432_, 2, v_v_292_);
lean_ctor_set(v_reuseFailAlloc_432_, 3, v_l_297_);
lean_ctor_set(v_reuseFailAlloc_432_, 4, v_r_298_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
else
{
lean_object* v_impl_433_; lean_object* v___x_434_; 
lean_dec(v_size_294_);
v_impl_433_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_k_291_, v_v_292_, v_l_297_);
v___x_434_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_298_))
{
lean_object* v_size_435_; lean_object* v_size_436_; lean_object* v_k_437_; lean_object* v_v_438_; lean_object* v_l_439_; lean_object* v_r_440_; lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v___x_443_; 
v_size_435_ = lean_ctor_get(v_r_298_, 0);
v_size_436_ = lean_ctor_get(v_impl_433_, 0);
v_k_437_ = lean_ctor_get(v_impl_433_, 1);
v_v_438_ = lean_ctor_get(v_impl_433_, 2);
v_l_439_ = lean_ctor_get(v_impl_433_, 3);
v_r_440_ = lean_ctor_get(v_impl_433_, 4);
lean_inc(v_r_440_);
v___x_441_ = lean_unsigned_to_nat(3u);
v___x_442_ = lean_nat_mul(v___x_441_, v_size_435_);
v___x_443_ = lean_nat_dec_lt(v___x_442_, v_size_436_);
lean_dec(v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_447_; 
lean_dec(v_r_440_);
v___x_444_ = lean_nat_add(v___x_434_, v_size_436_);
v___x_445_ = lean_nat_add(v___x_444_, v_size_435_);
lean_dec(v___x_444_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 3, v_impl_433_);
lean_ctor_set(v___x_300_, 0, v___x_445_);
v___x_447_ = v___x_300_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v___x_445_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_448_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_448_, 3, v_impl_433_);
lean_ctor_set(v_reuseFailAlloc_448_, 4, v_r_298_);
v___x_447_ = v_reuseFailAlloc_448_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
return v___x_447_;
}
}
else
{
lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_505_; 
lean_inc(v_l_439_);
lean_inc(v_v_438_);
lean_inc(v_k_437_);
lean_inc(v_size_436_);
v_isSharedCheck_505_ = !lean_is_exclusive(v_impl_433_);
if (v_isSharedCheck_505_ == 0)
{
lean_object* v_unused_506_; lean_object* v_unused_507_; lean_object* v_unused_508_; lean_object* v_unused_509_; lean_object* v_unused_510_; 
v_unused_506_ = lean_ctor_get(v_impl_433_, 4);
lean_dec(v_unused_506_);
v_unused_507_ = lean_ctor_get(v_impl_433_, 3);
lean_dec(v_unused_507_);
v_unused_508_ = lean_ctor_get(v_impl_433_, 2);
lean_dec(v_unused_508_);
v_unused_509_ = lean_ctor_get(v_impl_433_, 1);
lean_dec(v_unused_509_);
v_unused_510_ = lean_ctor_get(v_impl_433_, 0);
lean_dec(v_unused_510_);
v___x_450_ = v_impl_433_;
v_isShared_451_ = v_isSharedCheck_505_;
goto v_resetjp_449_;
}
else
{
lean_dec(v_impl_433_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_505_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v_size_452_; lean_object* v_size_453_; lean_object* v_k_454_; lean_object* v_v_455_; lean_object* v_l_456_; lean_object* v_r_457_; lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v_size_452_ = lean_ctor_get(v_l_439_, 0);
v_size_453_ = lean_ctor_get(v_r_440_, 0);
v_k_454_ = lean_ctor_get(v_r_440_, 1);
v_v_455_ = lean_ctor_get(v_r_440_, 2);
v_l_456_ = lean_ctor_get(v_r_440_, 3);
v_r_457_ = lean_ctor_get(v_r_440_, 4);
v___x_458_ = lean_unsigned_to_nat(2u);
v___x_459_ = lean_nat_mul(v___x_458_, v_size_452_);
v___x_460_ = lean_nat_dec_lt(v_size_453_, v___x_459_);
lean_dec(v___x_459_);
if (v___x_460_ == 0)
{
lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_489_; 
lean_inc(v_r_457_);
lean_inc(v_l_456_);
lean_inc(v_v_455_);
lean_inc(v_k_454_);
v_isSharedCheck_489_ = !lean_is_exclusive(v_r_440_);
if (v_isSharedCheck_489_ == 0)
{
lean_object* v_unused_490_; lean_object* v_unused_491_; lean_object* v_unused_492_; lean_object* v_unused_493_; lean_object* v_unused_494_; 
v_unused_490_ = lean_ctor_get(v_r_440_, 4);
lean_dec(v_unused_490_);
v_unused_491_ = lean_ctor_get(v_r_440_, 3);
lean_dec(v_unused_491_);
v_unused_492_ = lean_ctor_get(v_r_440_, 2);
lean_dec(v_unused_492_);
v_unused_493_ = lean_ctor_get(v_r_440_, 1);
lean_dec(v_unused_493_);
v_unused_494_ = lean_ctor_get(v_r_440_, 0);
lean_dec(v_unused_494_);
v___x_462_ = v_r_440_;
v_isShared_463_ = v_isSharedCheck_489_;
goto v_resetjp_461_;
}
else
{
lean_dec(v_r_440_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_489_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; lean_object* v___x_477_; lean_object* v___y_479_; 
v___x_464_ = lean_nat_add(v___x_434_, v_size_436_);
lean_dec(v_size_436_);
v___x_465_ = lean_nat_add(v___x_464_, v_size_435_);
lean_dec(v___x_464_);
v___x_477_ = lean_nat_add(v___x_434_, v_size_452_);
if (!lean_is_scalar(v_l_456_))
{
lean_object* v_size_487_; 
v_size_487_ = lean_ctor_get(v_l_456_, 0);
lean_inc(v_size_487_);
v___y_479_ = v_size_487_;
goto v___jp_478_;
}
else
{
lean_object* v___x_488_; 
v___x_488_ = lean_unsigned_to_nat(0u);
v___y_479_ = v___x_488_;
goto v___jp_478_;
}
v___jp_466_:
{
lean_object* v___x_470_; lean_object* v___x_472_; 
v___x_470_ = lean_nat_add(v___y_468_, v___y_469_);
lean_dec(v___y_469_);
lean_dec(v___y_468_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_r_298_);
lean_ctor_set(v___x_462_, 3, v_r_457_);
lean_ctor_set(v___x_462_, 2, v_v_296_);
lean_ctor_set(v___x_462_, 1, v_k_295_);
lean_ctor_set(v___x_462_, 0, v___x_470_);
v___x_472_ = v___x_462_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_470_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_476_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_476_, 3, v_r_457_);
lean_ctor_set(v_reuseFailAlloc_476_, 4, v_r_298_);
v___x_472_ = v_reuseFailAlloc_476_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_object* v___x_474_; 
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 4, v___x_472_);
lean_ctor_set(v___x_450_, 3, v___y_467_);
lean_ctor_set(v___x_450_, 2, v_v_455_);
lean_ctor_set(v___x_450_, 1, v_k_454_);
lean_ctor_set(v___x_450_, 0, v___x_465_);
v___x_474_ = v___x_450_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_k_454_);
lean_ctor_set(v_reuseFailAlloc_475_, 2, v_v_455_);
lean_ctor_set(v_reuseFailAlloc_475_, 3, v___y_467_);
lean_ctor_set(v_reuseFailAlloc_475_, 4, v___x_472_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
v___jp_478_:
{
lean_object* v___x_480_; lean_object* v___x_482_; 
v___x_480_ = lean_nat_add(v___x_477_, v___y_479_);
lean_dec(v___y_479_);
lean_dec(v___x_477_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_l_456_);
lean_ctor_set(v___x_300_, 3, v_l_439_);
lean_ctor_set(v___x_300_, 2, v_v_438_);
lean_ctor_set(v___x_300_, 1, v_k_437_);
lean_ctor_set(v___x_300_, 0, v___x_480_);
v___x_482_ = v___x_300_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_480_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v_k_437_);
lean_ctor_set(v_reuseFailAlloc_486_, 2, v_v_438_);
lean_ctor_set(v_reuseFailAlloc_486_, 3, v_l_439_);
lean_ctor_set(v_reuseFailAlloc_486_, 4, v_l_456_);
v___x_482_ = v_reuseFailAlloc_486_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_483_; 
v___x_483_ = lean_nat_add(v___x_434_, v_size_435_);
if (!lean_is_scalar(v_r_457_))
{
lean_object* v_size_484_; 
v_size_484_ = lean_ctor_get(v_r_457_, 0);
lean_inc(v_size_484_);
v___y_467_ = v___x_482_;
v___y_468_ = v___x_483_;
v___y_469_ = v_size_484_;
goto v___jp_466_;
}
else
{
lean_object* v___x_485_; 
v___x_485_ = lean_unsigned_to_nat(0u);
v___y_467_ = v___x_482_;
v___y_468_ = v___x_483_;
v___y_469_ = v___x_485_;
goto v___jp_466_;
}
}
}
}
}
else
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_500_; 
v___x_495_ = lean_nat_add(v___x_434_, v_size_436_);
lean_dec(v_size_436_);
v___x_496_ = lean_nat_add(v___x_495_, v_size_435_);
lean_dec(v___x_495_);
v___x_497_ = lean_nat_add(v___x_434_, v_size_435_);
v___x_498_ = lean_nat_add(v___x_497_, v_size_453_);
lean_dec(v___x_497_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 4, v_r_298_);
lean_ctor_set(v___x_450_, 3, v_r_440_);
lean_ctor_set(v___x_450_, 2, v_v_296_);
lean_ctor_set(v___x_450_, 1, v_k_295_);
lean_ctor_set(v___x_450_, 0, v___x_498_);
v___x_500_ = v___x_450_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_498_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_504_, 3, v_r_440_);
lean_ctor_set(v_reuseFailAlloc_504_, 4, v_r_298_);
v___x_500_ = v_reuseFailAlloc_504_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
lean_object* v___x_502_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v___x_500_);
lean_ctor_set(v___x_300_, 3, v_l_439_);
lean_ctor_set(v___x_300_, 2, v_v_438_);
lean_ctor_set(v___x_300_, 1, v_k_437_);
lean_ctor_set(v___x_300_, 0, v___x_496_);
v___x_502_ = v___x_300_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_496_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_k_437_);
lean_ctor_set(v_reuseFailAlloc_503_, 2, v_v_438_);
lean_ctor_set(v_reuseFailAlloc_503_, 3, v_l_439_);
lean_ctor_set(v_reuseFailAlloc_503_, 4, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
}
}
else
{
lean_object* v_l_511_; 
v_l_511_ = lean_ctor_get(v_impl_433_, 3);
if (!lean_is_scalar(v_l_511_))
{
lean_object* v_r_512_; lean_object* v_k_513_; lean_object* v_v_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_525_; 
lean_inc_ref(v_l_511_);
v_r_512_ = lean_ctor_get(v_impl_433_, 4);
v_k_513_ = lean_ctor_get(v_impl_433_, 1);
v_v_514_ = lean_ctor_get(v_impl_433_, 2);
v_isSharedCheck_525_ = !lean_is_exclusive(v_impl_433_);
if (v_isSharedCheck_525_ == 0)
{
lean_object* v_unused_526_; lean_object* v_unused_527_; 
v_unused_526_ = lean_ctor_get(v_impl_433_, 3);
lean_dec(v_unused_526_);
v_unused_527_ = lean_ctor_get(v_impl_433_, 0);
lean_dec(v_unused_527_);
v___x_516_ = v_impl_433_;
v_isShared_517_ = v_isSharedCheck_525_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_r_512_);
lean_inc(v_v_514_);
lean_inc(v_k_513_);
lean_dec(v_impl_433_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_525_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_512_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 3, v_r_512_);
lean_ctor_set(v___x_516_, 2, v_v_296_);
lean_ctor_set(v___x_516_, 1, v_k_295_);
lean_ctor_set(v___x_516_, 0, v___x_434_);
v___x_520_ = v___x_516_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v_r_512_);
lean_ctor_set(v_reuseFailAlloc_524_, 4, v_r_512_);
v___x_520_ = v_reuseFailAlloc_524_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_522_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v___x_520_);
lean_ctor_set(v___x_300_, 3, v_l_511_);
lean_ctor_set(v___x_300_, 2, v_v_514_);
lean_ctor_set(v___x_300_, 1, v_k_513_);
lean_ctor_set(v___x_300_, 0, v___x_518_);
v___x_522_ = v___x_300_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v_k_513_);
lean_ctor_set(v_reuseFailAlloc_523_, 2, v_v_514_);
lean_ctor_set(v_reuseFailAlloc_523_, 3, v_l_511_);
lean_ctor_set(v_reuseFailAlloc_523_, 4, v___x_520_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return v___x_522_;
}
}
}
}
else
{
lean_object* v_r_528_; 
v_r_528_ = lean_ctor_get(v_impl_433_, 4);
lean_inc(v_r_528_);
if (!lean_is_scalar(v_r_528_))
{
lean_object* v_k_529_; lean_object* v_v_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_553_; 
lean_inc(v_l_511_);
v_k_529_ = lean_ctor_get(v_impl_433_, 1);
v_v_530_ = lean_ctor_get(v_impl_433_, 2);
v_isSharedCheck_553_ = !lean_is_exclusive(v_impl_433_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; lean_object* v_unused_555_; lean_object* v_unused_556_; 
v_unused_554_ = lean_ctor_get(v_impl_433_, 4);
lean_dec(v_unused_554_);
v_unused_555_ = lean_ctor_get(v_impl_433_, 3);
lean_dec(v_unused_555_);
v_unused_556_ = lean_ctor_get(v_impl_433_, 0);
lean_dec(v_unused_556_);
v___x_532_ = v_impl_433_;
v_isShared_533_ = v_isSharedCheck_553_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_v_530_);
lean_inc(v_k_529_);
lean_dec(v_impl_433_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_553_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v_k_534_; lean_object* v_v_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_549_; 
v_k_534_ = lean_ctor_get(v_r_528_, 1);
v_v_535_ = lean_ctor_get(v_r_528_, 2);
v_isSharedCheck_549_ = !lean_is_exclusive(v_r_528_);
if (v_isSharedCheck_549_ == 0)
{
lean_object* v_unused_550_; lean_object* v_unused_551_; lean_object* v_unused_552_; 
v_unused_550_ = lean_ctor_get(v_r_528_, 4);
lean_dec(v_unused_550_);
v_unused_551_ = lean_ctor_get(v_r_528_, 3);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_r_528_, 0);
lean_dec(v_unused_552_);
v___x_537_ = v_r_528_;
v_isShared_538_ = v_isSharedCheck_549_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_v_535_);
lean_inc(v_k_534_);
lean_dec(v_r_528_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_549_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; lean_object* v___x_541_; 
v___x_539_ = lean_unsigned_to_nat(3u);
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 4, v_l_511_);
lean_ctor_set(v___x_537_, 3, v_l_511_);
lean_ctor_set(v___x_537_, 2, v_v_530_);
lean_ctor_set(v___x_537_, 1, v_k_529_);
lean_ctor_set(v___x_537_, 0, v___x_434_);
v___x_541_ = v___x_537_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_k_529_);
lean_ctor_set(v_reuseFailAlloc_548_, 2, v_v_530_);
lean_ctor_set(v_reuseFailAlloc_548_, 3, v_l_511_);
lean_ctor_set(v_reuseFailAlloc_548_, 4, v_l_511_);
v___x_541_ = v_reuseFailAlloc_548_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
lean_object* v___x_543_; 
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 4, v_l_511_);
lean_ctor_set(v___x_532_, 2, v_v_296_);
lean_ctor_set(v___x_532_, 1, v_k_295_);
lean_ctor_set(v___x_532_, 0, v___x_434_);
v___x_543_ = v___x_532_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_547_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_547_, 3, v_l_511_);
lean_ctor_set(v_reuseFailAlloc_547_, 4, v_l_511_);
v___x_543_ = v_reuseFailAlloc_547_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
lean_object* v___x_545_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v___x_543_);
lean_ctor_set(v___x_300_, 3, v___x_541_);
lean_ctor_set(v___x_300_, 2, v_v_535_);
lean_ctor_set(v___x_300_, 1, v_k_534_);
lean_ctor_set(v___x_300_, 0, v___x_539_);
v___x_545_ = v___x_300_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_k_534_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v_v_535_);
lean_ctor_set(v_reuseFailAlloc_546_, 3, v___x_541_);
lean_ctor_set(v_reuseFailAlloc_546_, 4, v___x_543_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
}
}
}
else
{
lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_557_ = lean_unsigned_to_nat(2u);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 4, v_r_528_);
lean_ctor_set(v___x_300_, 3, v_impl_433_);
lean_ctor_set(v___x_300_, 0, v___x_557_);
v___x_559_ = v___x_300_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_560_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_560_, 3, v_impl_433_);
lean_ctor_set(v_reuseFailAlloc_560_, 4, v_r_528_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_562_ = lean_unsigned_to_nat(1u);
v___x_563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
lean_ctor_set(v___x_563_, 1, v_k_291_);
lean_ctor_set(v___x_563_, 2, v_v_292_);
lean_ctor_set(v___x_563_, 3, v_t_293_);
lean_ctor_set(v___x_563_, 4, v_t_293_);
return v___x_563_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(lean_object* v_p_564_, uint8_t v_d_565_, lean_object* v_00_u03b4_566_){
_start:
{
lean_object* v_changesBefore_567_; lean_object* v_changesAfter_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_577_; 
v_changesBefore_567_ = lean_ctor_get(v_00_u03b4_566_, 0);
v_changesAfter_568_ = lean_ctor_get(v_00_u03b4_566_, 1);
v_isSharedCheck_577_ = !lean_is_exclusive(v_00_u03b4_566_);
if (v_isSharedCheck_577_ == 0)
{
v___x_570_ = v_00_u03b4_566_;
v_isShared_571_ = v_isSharedCheck_577_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_changesAfter_568_);
lean_inc(v_changesBefore_567_);
lean_dec(v_00_u03b4_566_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_577_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_572_ = lean_box(v_d_565_);
v___x_573_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_p_564_, v___x_572_, v_changesBefore_567_);
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 0, v___x_573_);
v___x_575_ = v___x_570_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_573_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_changesAfter_568_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange___boxed(lean_object* v_p_578_, lean_object* v_d_579_, lean_object* v_00_u03b4_580_){
_start:
{
uint8_t v_d_boxed_581_; lean_object* v_res_582_; 
v_d_boxed_581_ = lean_unbox(v_d_579_);
v_res_582_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(v_p_578_, v_d_boxed_581_, v_00_u03b4_580_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0(lean_object* v_00_u03b2_583_, lean_object* v_k_584_, lean_object* v_v_585_, lean_object* v_t_586_, lean_object* v_hl_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_k_584_, v_v_585_, v_t_586_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange(lean_object* v_p_589_, uint8_t v_d_590_, lean_object* v_00_u03b4_591_){
_start:
{
lean_object* v_changesBefore_592_; lean_object* v_changesAfter_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_602_; 
v_changesBefore_592_ = lean_ctor_get(v_00_u03b4_591_, 0);
v_changesAfter_593_ = lean_ctor_get(v_00_u03b4_591_, 1);
v_isSharedCheck_602_ = !lean_is_exclusive(v_00_u03b4_591_);
if (v_isSharedCheck_602_ == 0)
{
v___x_595_ = v_00_u03b4_591_;
v_isShared_596_ = v_isSharedCheck_602_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_changesAfter_593_);
lean_inc(v_changesBefore_592_);
lean_dec(v_00_u03b4_591_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_602_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_600_; 
v___x_597_ = lean_box(v_d_590_);
v___x_598_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_p_589_, v___x_597_, v_changesAfter_593_);
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v___x_598_);
v___x_600_ = v___x_595_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_changesBefore_592_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v___x_598_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange___boxed(lean_object* v_p_603_, lean_object* v_d_604_, lean_object* v_00_u03b4_605_){
_start:
{
uint8_t v_d_boxed_606_; lean_object* v_res_607_; 
v_d_boxed_606_ = lean_unbox(v_d_604_);
v_res_607_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange(v_p_603_, v_d_boxed_606_, v_00_u03b4_605_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(lean_object* v_before_608_, lean_object* v_after_609_, uint8_t v_d_610_){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_611_ = lean_box(1);
v___x_612_ = lean_box(v_d_610_);
v___x_613_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_before_608_, v___x_612_, v___x_611_);
v___x_614_ = lean_box(v_d_610_);
v___x_615_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_after_609_, v___x_614_, v___x_611_);
v___x_616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_616_, 0, v___x_613_);
lean_ctor_set(v___x_616_, 1, v___x_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos___boxed(lean_object* v_before_617_, lean_object* v_after_618_, lean_object* v_d_619_){
_start:
{
uint8_t v_d_boxed_620_; lean_object* v_res_621_; 
v_d_boxed_620_ = lean_unbox(v_d_619_);
v_res_621_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v_before_617_, v_after_618_, v_d_boxed_620_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(lean_object* v_before_622_, lean_object* v_after_623_, uint8_t v_d_624_){
_start:
{
lean_object* v_pos_625_; lean_object* v_pos_626_; lean_object* v___x_627_; 
v_pos_625_ = lean_ctor_get(v_before_622_, 1);
lean_inc(v_pos_625_);
lean_dec_ref(v_before_622_);
v_pos_626_ = lean_ctor_get(v_after_623_, 1);
lean_inc(v_pos_626_);
lean_dec_ref(v_after_623_);
v___x_627_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v_pos_625_, v_pos_626_, v_d_624_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange___boxed(lean_object* v_before_628_, lean_object* v_after_629_, lean_object* v_d_630_){
_start:
{
uint8_t v_d_boxed_631_; lean_object* v_res_632_; 
v_d_boxed_631_ = lean_unbox(v_d_630_);
v_res_632_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_628_, v_after_629_, v_d_boxed_631_);
return v_res_632_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(lean_object* v_d_633_){
_start:
{
lean_object* v_changesAfter_634_; 
v_changesAfter_634_ = lean_ctor_get(v_d_633_, 1);
if (!lean_is_scalar(v_changesAfter_634_))
{
uint8_t v___x_635_; 
v___x_635_ = 0;
return v___x_635_;
}
else
{
lean_object* v_changesBefore_636_; 
v_changesBefore_636_ = lean_ctor_get(v_d_633_, 0);
if (!lean_is_scalar(v_changesBefore_636_))
{
uint8_t v___x_637_; 
v___x_637_ = 0;
return v___x_637_;
}
else
{
uint8_t v___x_638_; 
v___x_638_ = 1;
return v___x_638_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty___boxed(lean_object* v_d_639_){
_start:
{
uint8_t v_res_640_; lean_object* v_r_641_; 
v_res_640_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(v_d_639_);
lean_dec_ref(v_d_639_);
v_r_641_ = lean_box(v_res_640_);
return v_r_641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0(lean_object* v_k_642_, lean_object* v_b_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v___x_649_; 
lean_inc(v___y_647_);
lean_inc_ref(v___y_646_);
lean_inc(v___y_645_);
lean_inc_ref(v___y_644_);
v___x_649_ = lean_apply_6(v_k_642_, v_b_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_649_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_649_);
lean_dec_ref(v___x_649_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0___boxed(lean_object* v_k_650_, lean_object* v_b_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0(v_k_650_, v_b_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(lean_object* v_name_658_, uint8_t v_bi_659_, lean_object* v_type_660_, lean_object* v_k_661_, uint8_t v_kind_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
lean_object* v___f_668_; lean_object* v___y_669_; uint8_t v___y_670_; 
v___f_668_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_668_, 0, v_k_661_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_658_, v_bi_659_, v_type_660_, v___f_668_, v_kind_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_);
v___y_669_ = _res.v0;
v___y_670_ = _res.v1;
}
if (v___y_670_ == 0)
{
uint8_t v_tag_671_; 
v_tag_671_ = 0;
struct lean_results_1 _res = {v___y_669_, v_tag_671_};
return _res;
}
else
{
uint8_t v_tag_672_; 
v_tag_672_ = 1;
struct lean_results_1 _res = {v___y_669_, v_tag_672_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___boxed(lean_object* v_name_673_, lean_object* v_bi_674_, lean_object* v_type_675_, lean_object* v_k_676_, lean_object* v_kind_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
uint8_t v_bi_boxed_683_; uint8_t v_kind_boxed_684_; lean_object* v_res_685_; 
v_bi_boxed_683_ = lean_unbox(v_bi_674_);
v_kind_boxed_684_ = lean_unbox(v_kind_677_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(v_name_673_, v_bi_boxed_683_, v_type_675_, v_k_676_, v_kind_boxed_684_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6(lean_object* v_00_u03b1_686_, lean_object* v_name_687_, uint8_t v_bi_688_, lean_object* v_type_689_, lean_object* v_k_690_, uint8_t v_kind_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(v_name_687_, v_bi_688_, v_type_689_, v_k_690_, v_kind_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___boxed(lean_object* v_00_u03b1_699_, lean_object* v_name_700_, lean_object* v_bi_701_, lean_object* v_type_702_, lean_object* v_k_703_, lean_object* v_kind_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_){
_start:
{
uint8_t v_bi_boxed_710_; uint8_t v_kind_boxed_711_; lean_object* v_res_712_; 
v_bi_boxed_710_ = lean_unbox(v_bi_701_);
v_kind_boxed_711_ = lean_unbox(v_kind_704_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6(v_00_u03b1_699_, v_name_700_, v_bi_boxed_710_, v_type_702_, v_k_703_, v_kind_boxed_711_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
v_res_712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_712_, 0, _res.v0);
}
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(uint8_t v_b_u2082_713_, lean_object* v_k_714_, lean_object* v_t_715_){
_start:
{
if (!lean_is_scalar(v_t_715_))
{
lean_object* v_size_716_; lean_object* v_k_717_; lean_object* v_v_718_; lean_object* v_l_719_; lean_object* v_r_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_734_; 
v_size_716_ = lean_ctor_get(v_t_715_, 0);
v_k_717_ = lean_ctor_get(v_t_715_, 1);
v_v_718_ = lean_ctor_get(v_t_715_, 2);
v_l_719_ = lean_ctor_get(v_t_715_, 3);
v_r_720_ = lean_ctor_get(v_t_715_, 4);
v_isSharedCheck_734_ = !lean_is_exclusive(v_t_715_);
if (v_isSharedCheck_734_ == 0)
{
v___x_722_ = v_t_715_;
v_isShared_723_ = v_isSharedCheck_734_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_r_720_);
lean_inc(v_l_719_);
lean_inc(v_v_718_);
lean_inc(v_k_717_);
lean_inc(v_size_716_);
lean_dec(v_t_715_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_734_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
uint8_t v___x_724_; 
v___x_724_ = lean_nat_dec_lt(v_k_714_, v_k_717_);
if (v___x_724_ == 0)
{
uint8_t v___x_725_; 
v___x_725_ = lean_nat_dec_eq(v_k_714_, v_k_717_);
if (v___x_725_ == 0)
{
lean_object* v_impl_726_; lean_object* v___x_727_; 
lean_del_object(v___x_722_);
lean_dec(v_size_716_);
v_impl_726_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_713_, v_k_714_, v_r_720_);
v___x_727_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_717_, v_v_718_, v_l_719_, v_impl_726_);
return v___x_727_;
}
else
{
lean_object* v___x_728_; lean_object* v___x_730_; 
lean_dec(v_v_718_);
lean_dec(v_k_717_);
v___x_728_ = lean_box(v_b_u2082_713_);
if (v_isShared_723_ == 0)
{
lean_ctor_set(v___x_722_, 2, v___x_728_);
lean_ctor_set(v___x_722_, 1, v_k_714_);
v___x_730_ = v___x_722_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_size_716_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_k_714_);
lean_ctor_set(v_reuseFailAlloc_731_, 2, v___x_728_);
lean_ctor_set(v_reuseFailAlloc_731_, 3, v_l_719_);
lean_ctor_set(v_reuseFailAlloc_731_, 4, v_r_720_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
}
else
{
lean_object* v_impl_732_; lean_object* v___x_733_; 
lean_del_object(v___x_722_);
lean_dec(v_size_716_);
v_impl_732_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_713_, v_k_714_, v_l_719_);
v___x_733_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_717_, v_v_718_, v_impl_732_, v_r_720_);
return v___x_733_;
}
}
}
else
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_735_ = lean_unsigned_to_nat(1u);
v___x_736_ = lean_box(v_b_u2082_713_);
v___x_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_737_, 0, v___x_735_);
lean_ctor_set(v___x_737_, 1, v_k_714_);
lean_ctor_set(v___x_737_, 2, v___x_736_);
lean_ctor_set(v___x_737_, 3, v_t_715_);
lean_ctor_set(v___x_737_, 4, v_t_715_);
return v___x_737_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg___boxed(lean_object* v_b_u2082_738_, lean_object* v_k_739_, lean_object* v_t_740_){
_start:
{
uint8_t v_b_u2082_boxed_741_; lean_object* v_res_742_; 
v_b_u2082_boxed_741_ = lean_unbox(v_b_u2082_738_);
v_res_742_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_boxed_741_, v_k_739_, v_t_740_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(lean_object* v_init_743_, lean_object* v_x_744_){
_start:
{
if (!lean_is_scalar(v_x_744_))
{
lean_object* v_k_745_; lean_object* v_v_746_; lean_object* v_l_747_; lean_object* v_r_748_; lean_object* v___x_749_; uint8_t v___x_750_; lean_object* v___x_751_; 
v_k_745_ = lean_ctor_get(v_x_744_, 1);
lean_inc(v_k_745_);
v_v_746_ = lean_ctor_get(v_x_744_, 2);
lean_inc(v_v_746_);
v_l_747_ = lean_ctor_get(v_x_744_, 3);
lean_inc(v_l_747_);
v_r_748_ = lean_ctor_get(v_x_744_, 4);
lean_inc(v_r_748_);
lean_dec_ref_known(v_x_744_, 5);
v___x_749_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_init_743_, v_l_747_);
v___x_750_ = lean_unbox(v_v_746_);
lean_dec(v_v_746_);
v___x_751_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v___x_750_, v_k_745_, v___x_749_);
v_init_743_ = v___x_751_;
v_x_744_ = v_r_748_;
goto _start;
}
else
{
return v_init_743_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(lean_object* v_as_753_, size_t v_i_754_, size_t v_stop_755_, lean_object* v_b_756_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = lean_usize_dec_eq(v_i_754_, v_stop_755_);
if (v___x_757_ == 0)
{
lean_object* v_changesBefore_758_; lean_object* v_changesAfter_759_; lean_object* v___x_760_; lean_object* v_changesBefore_761_; lean_object* v_changesAfter_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_774_; 
v_changesBefore_758_ = lean_ctor_get(v_b_756_, 0);
lean_inc(v_changesBefore_758_);
v_changesAfter_759_ = lean_ctor_get(v_b_756_, 1);
lean_inc(v_changesAfter_759_);
lean_dec_ref(v_b_756_);
v___x_760_ = lean_array_uget(v_as_753_, v_i_754_);
v_changesBefore_761_ = lean_ctor_get(v___x_760_, 0);
v_changesAfter_762_ = lean_ctor_get(v___x_760_, 1);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_774_ == 0)
{
v___x_764_ = v___x_760_;
v_isShared_765_ = v_isSharedCheck_774_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_changesAfter_762_);
lean_inc(v_changesBefore_761_);
lean_dec(v___x_760_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_774_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_769_; 
v___x_766_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesBefore_758_, v_changesBefore_761_);
v___x_767_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesAfter_759_, v_changesAfter_762_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 1, v___x_767_);
lean_ctor_set(v___x_764_, 0, v___x_766_);
v___x_769_ = v___x_764_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v___x_767_);
v___x_769_ = v_reuseFailAlloc_773_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
size_t v___x_770_; size_t v___x_771_; 
v___x_770_ = ((size_t)1ULL);
v___x_771_ = lean_usize_add(v_i_754_, v___x_770_);
v_i_754_ = v___x_771_;
v_b_756_ = v___x_769_;
goto _start;
}
}
}
else
{
return v_b_756_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9___boxed(lean_object* v_as_775_, lean_object* v_i_776_, lean_object* v_stop_777_, lean_object* v_b_778_){
_start:
{
size_t v_i_boxed_779_; size_t v_stop_boxed_780_; lean_object* v_res_781_; 
v_i_boxed_779_ = lean_unbox_usize(v_i_776_);
lean_dec(v_i_776_);
v_stop_boxed_780_ = lean_unbox_usize(v_stop_777_);
lean_dec(v_stop_777_);
v_res_781_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(v_as_775_, v_i_boxed_779_, v_stop_boxed_780_, v_b_778_);
lean_dec_ref(v_as_775_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(lean_object* v_msgData_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v___x_788_; lean_object* v_env_789_; uint8_t v___x_790_; lean_object* v_env_791_; lean_object* v___x_792_; lean_object* v_toCold_793_; lean_object* v_mctx_794_; lean_object* v_lctx_795_; lean_object* v_options_796_; lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v_tag_799_; 
v___x_788_ = lean_st_ref_get(v___y_786_);
v_env_789_ = lean_ctor_get(v___x_788_, 0);
lean_inc_ref(v_env_789_);
lean_dec(v___x_788_);
v___x_790_ = 0;
v_env_791_ = l_Lean_Environment_setRecordingDeps(v_env_789_, v___x_790_);
v___x_792_ = lean_st_ref_get(v___y_784_);
v_toCold_793_ = lean_ctor_get(v___y_785_, 0);
v_mctx_794_ = lean_ctor_get(v___x_792_, 0);
lean_inc_ref(v_mctx_794_);
lean_dec(v___x_792_);
v_lctx_795_ = lean_ctor_get(v___y_783_, 2);
v_options_796_ = lean_ctor_get(v_toCold_793_, 2);
lean_inc_ref(v_options_796_);
lean_inc_ref(v_lctx_795_);
v___x_797_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_797_, 0, v_env_791_);
lean_ctor_set(v___x_797_, 1, v_mctx_794_);
lean_ctor_set(v___x_797_, 2, v_lctx_795_);
lean_ctor_set(v___x_797_, 3, v_options_796_);
v___x_798_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_798_, 0, v___x_797_);
lean_ctor_set(v___x_798_, 1, v_msgData_782_);
v_tag_799_ = 0;
struct lean_results_1 _res = {v___x_798_, v_tag_799_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4___boxed(lean_object* v_msgData_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
lean_object* v_res_806_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(v_msgData_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
v_res_806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_806_, 0, _res.v0);
}
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
return v_res_806_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(lean_object* v_msg_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
lean_object* v_ref_813_; lean_object* v___y_814_; uint8_t v___y_815_; lean_object* v___x_816_; uint8_t v_tag_817_; 
v_ref_813_ = lean_ctor_get(v___y_810_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(v_msg_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v___y_814_ = _res.v0;
v___y_815_ = _res.v1;
}
lean_inc(v_ref_813_);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v_ref_813_);
lean_ctor_set(v___x_816_, 1, v___y_814_);
v_tag_817_ = 1;
struct lean_results_1 _res = {v___x_816_, v_tag_817_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg___boxed(lean_object* v_msg_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v_res_824_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v_msg_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
v_res_824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_824_, 0, _res.v0);
}
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
return v_res_824_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(lean_object* v_x_825_, lean_object* v_x_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
if (!lean_is_scalar(v_x_825_))
{
lean_object* v_head_834_; lean_object* v_tail_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_847_; 
v_head_834_ = lean_ctor_get(v_x_825_, 0);
v_tail_835_ = lean_ctor_get(v_x_825_, 1);
v_isSharedCheck_847_ = !lean_is_exclusive(v_x_825_);
if (v_isSharedCheck_847_ == 0)
{
v___x_837_ = v_x_825_;
v_isShared_838_ = v_isSharedCheck_847_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_tail_835_);
lean_inc(v_head_834_);
lean_dec(v_x_825_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_847_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___y_839_; uint8_t v___y_840_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v_head_834_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
if (v___y_840_ == 0)
{
lean_object* v___x_842_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v_x_826_);
lean_ctor_set(v___x_837_, 0, v___y_839_);
v___x_842_ = v___x_837_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___y_839_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_x_826_);
v___x_842_ = v_reuseFailAlloc_845_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
v_x_825_ = v_tail_835_;
v_x_826_ = v___x_842_;
goto _start;
}
}
else
{
uint8_t v_tag_846_; 
lean_del_object(v___x_837_);
lean_dec(v_tail_835_);
lean_dec(v_x_826_);
v_tag_846_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_846_};
return _res;
}
}
}
else
{
lean_object* v___x_832_; uint8_t v_tag_833_; 
v___x_832_ = l_List_reverse___redArg(v_x_826_);
v_tag_833_ = 0;
struct lean_results_1 _res = {v___x_832_, v_tag_833_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2___boxed(lean_object* v_x_848_, lean_object* v_x_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_){
_start:
{
lean_object* v_res_855_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(v_x_848_, v_x_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
return v_res_855_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(lean_object* v_upperBound_856_, lean_object* v_before_857_, lean_object* v_a_858_, lean_object* v_b_859_){
_start:
{
uint8_t v___x_861_; 
v___x_861_ = lean_nat_dec_lt(v_a_858_, v_upperBound_856_);
if (v___x_861_ == 0)
{
uint8_t v_tag_862_; 
lean_dec(v_a_858_);
lean_dec_ref(v_before_857_);
v_tag_862_ = 0;
struct lean_results_1 _res = {v_b_859_, v_tag_862_};
return _res;
}
else
{
lean_object* v_pos_863_; lean_object* v___x_864_; uint8_t v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v_pos_863_ = lean_ctor_get(v_before_857_, 1);
lean_inc(v_pos_863_);
lean_inc(v_a_858_);
v___x_864_ = l_Lean_SubExpr_Pos_pushNthBindingDomain(v_a_858_, v_pos_863_);
v___x_865_ = 1;
v___x_866_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(v___x_864_, v___x_865_, v_b_859_);
v___x_867_ = lean_unsigned_to_nat(1u);
v___x_868_ = lean_nat_add(v_a_858_, v___x_867_);
lean_dec(v_a_858_);
v_a_858_ = v___x_868_;
v_b_859_ = v___x_866_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg___boxed(lean_object* v_upperBound_871_, lean_object* v_before_872_, lean_object* v_a_873_, lean_object* v_b_874_, lean_object* v___y_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(v_upperBound_871_, v_before_872_, v_a_873_, v_b_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v_upperBound_871_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(lean_object* v_x_877_, lean_object* v_x_878_){
_start:
{
if (!lean_is_scalar(v_x_877_))
{
if (!lean_is_scalar(v_x_878_))
{
lean_object* v_head_881_; lean_object* v_tail_882_; lean_object* v_head_883_; lean_object* v_tail_884_; uint8_t v___x_885_; 
v_head_881_ = lean_ctor_get(v_x_877_, 0);
v_tail_882_ = lean_ctor_get(v_x_877_, 1);
v_head_883_ = lean_ctor_get(v_x_878_, 0);
lean_inc(v_head_883_);
v_tail_884_ = lean_ctor_get(v_x_878_, 1);
lean_inc(v_tail_884_);
lean_dec_ref_known(v_x_878_, 2);
v___x_885_ = lean_name_eq(v_head_881_, v_head_883_);
lean_dec(v_head_883_);
if (v___x_885_ == 0)
{
lean_object* v___x_886_; 
lean_dec(v_tail_884_);
v___x_886_ = lean_box(0);
return v___x_886_;
}
else
{
v_x_877_ = v_tail_882_;
v_x_878_ = v_tail_884_;
goto _start;
}
}
else
{
lean_object* v___x_880_; 
v___x_880_ = lean_box(0);
return v___x_880_;
}
}
else
{
lean_object* v___x_879_; 
v___x_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_879_, 0, v_x_878_);
return v___x_879_;
}
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0___boxed(lean_object* v_x_888_, lean_object* v_x_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(v_x_888_, v_x_889_);
lean_dec(v_x_888_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0(lean_object* v_l_u2081_891_, lean_object* v_l_u2082_892_){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_893_ = l_List_reverse___redArg(v_l_u2081_891_);
v___x_894_ = l_List_reverse___redArg(v_l_u2082_892_);
v___x_895_ = l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(v___x_893_, v___x_894_);
lean_dec(v___x_893_);
if (!lean_is_scalar(v___x_895_))
{
lean_object* v_val_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_904_; 
v_val_896_ = lean_ctor_get(v___x_895_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v___x_895_);
if (v_isSharedCheck_904_ == 0)
{
v___x_898_ = v___x_895_;
v_isShared_899_ = v_isSharedCheck_904_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_val_896_);
lean_dec(v___x_895_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_904_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_900_ = l_List_reverse___redArg(v_val_896_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 0, v___x_900_);
v___x_902_ = v___x_898_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
else
{
return v___x_895_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(lean_object* v_snd_905_, lean_object* v_before_906_, lean_object* v_after_907_, size_t v_sz_908_, size_t v_i_909_, lean_object* v_bs_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
uint8_t v___x_916_; 
v___x_916_ = lean_usize_dec_lt(v_i_909_, v_sz_908_);
if (v___x_916_ == 0)
{
uint8_t v_tag_917_; 
v_tag_917_ = 0;
struct lean_results_1 _res = {v_bs_910_, v_tag_917_};
return _res;
}
else
{
lean_object* v_v_918_; lean_object* v_fst_919_; lean_object* v_snd_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_944_; 
v_v_918_ = lean_array_uget(v_bs_910_, v_i_909_);
v_fst_919_ = lean_ctor_get(v_v_918_, 0);
v_snd_920_ = lean_ctor_get(v_v_918_, 1);
v_isSharedCheck_944_ = !lean_is_exclusive(v_v_918_);
if (v_isSharedCheck_944_ == 0)
{
v___x_922_ = v_v_918_;
v_isShared_923_ = v_isSharedCheck_944_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_snd_920_);
lean_inc(v_fst_919_);
lean_dec(v_v_918_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_944_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v_pos_924_; lean_object* v_pos_925_; lean_object* v___x_926_; lean_object* v_bs_x27_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_932_; 
v_pos_924_ = lean_ctor_get(v_before_906_, 1);
v_pos_925_ = lean_ctor_get(v_after_907_, 1);
v___x_926_ = lean_unsigned_to_nat(0u);
v_bs_x27_927_ = lean_array_uset(v_bs_910_, v_i_909_, v___x_926_);
v___x_928_ = lean_usize_to_nat(v_i_909_);
v___x_929_ = lean_array_get_size(v_snd_905_);
v___x_930_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_929_, v___x_928_, v_pos_924_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 1, v___x_930_);
v___x_932_ = v___x_922_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_fst_919_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v___x_930_);
v___x_932_ = v_reuseFailAlloc_943_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v___x_933_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_929_, v___x_928_, v_pos_925_);
lean_dec(v___x_928_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v_snd_920_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_932_, v___x_934_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
size_t v___x_937_; size_t v___x_938_; lean_object* v___x_939_; 
v___x_937_ = ((size_t)1ULL);
v___x_938_ = lean_usize_add(v_i_909_, v___x_937_);
v___x_939_ = lean_array_uset(v_bs_x27_927_, v_i_909_, v___y_935_);
v_i_909_ = v___x_938_;
v_bs_910_ = v___x_939_;
goto _start;
}
else
{
uint8_t v_tag_942_; 
lean_dec_ref(v_bs_x27_927_);
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_935_, v_tag_942_};
return _res;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0));
v___x_949_ = l_Lean_stringToMessageData(v___x_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0___boxed(lean_object* v_body_950_, lean_object* v_pos_951_, lean_object* v_body_952_, lean_object* v_pos_953_, lean_object* v_x_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0(v_body_950_, v_pos_951_, v_body_952_, v_pos_953_, v_x_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec_ref(v_x_954_);
lean_dec(v_pos_953_);
lean_dec_ref(v_body_952_);
lean_dec(v_pos_951_);
lean_dec_ref(v_body_950_);
return v_res_960_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(lean_object* v_before_961_, lean_object* v_after_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_){
_start:
{
lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v_a_974_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v___y_981_; lean_object* v___y_982_; lean_object* v___y_983_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v_a_986_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v_expr_1017_; 
v_expr_1017_ = lean_ctor_get(v_before_961_, 0);
if (lean_ptr_tag(v_expr_1017_) == 7)
{
lean_object* v_pos_1018_; lean_object* v_binderName_1019_; lean_object* v_binderType_1020_; lean_object* v_body_1021_; uint8_t v_binderInfo_1022_; lean_object* v_expr_1023_; lean_object* v_pos_1024_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; 
v_pos_1018_ = lean_ctor_get(v_before_961_, 1);
v_binderName_1019_ = lean_ctor_get(v_expr_1017_, 0);
v_binderType_1020_ = lean_ctor_get(v_expr_1017_, 1);
v_body_1021_ = lean_ctor_get(v_expr_1017_, 2);
v_binderInfo_1022_ = lean_ctor_get_uint8(v_expr_1017_, sizeof(void*)*3 + 8);
v_expr_1023_ = lean_ctor_get(v_after_962_, 0);
v_pos_1024_ = lean_ctor_get(v_after_962_, 1);
if (lean_ptr_tag(v_expr_1023_) == 7)
{
lean_object* v_binderName_1044_; lean_object* v_binderType_1045_; lean_object* v_body_1046_; uint8_t v_binderInfo_1047_; uint8_t v___x_1048_; 
v_binderName_1044_ = lean_ctor_get(v_expr_1023_, 0);
v_binderType_1045_ = lean_ctor_get(v_expr_1023_, 1);
v_body_1046_ = lean_ctor_get(v_expr_1023_, 2);
v_binderInfo_1047_ = lean_ctor_get_uint8(v_expr_1023_, sizeof(void*)*3 + 8);
v___x_1048_ = lean_name_eq(v_binderName_1019_, v_binderName_1044_);
if (v___x_1048_ == 0)
{
v___y_1026_ = v_a_963_;
v___y_1027_ = v_a_964_;
v___y_1028_ = v_a_965_;
v___y_1029_ = v_a_966_;
goto v___jp_1025_;
}
else
{
uint8_t v___x_1049_; 
v___x_1049_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1022_, v_binderInfo_1047_);
if (v___x_1049_ == 0)
{
v___y_1026_ = v_a_963_;
v___y_1027_ = v_a_964_;
v___y_1028_ = v_a_965_;
v___y_1029_ = v_a_966_;
goto v___jp_1025_;
}
else
{
lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1092_; 
lean_inc_ref(v_body_1046_);
lean_inc_ref(v_binderType_1045_);
lean_inc(v_pos_1024_);
lean_inc_ref(v_body_1021_);
lean_inc_ref(v_binderType_1020_);
lean_inc(v_binderName_1019_);
lean_inc(v_pos_1018_);
v_isSharedCheck_1092_ = !lean_is_exclusive(v_before_961_);
if (v_isSharedCheck_1092_ == 0)
{
lean_object* v_unused_1093_; lean_object* v_unused_1094_; 
v_unused_1093_ = lean_ctor_get(v_before_961_, 1);
lean_dec(v_unused_1093_);
v_unused_1094_ = lean_ctor_get(v_before_961_, 0);
lean_dec(v_unused_1094_);
v___x_1051_ = v_before_961_;
v_isShared_1052_ = v_isSharedCheck_1092_;
goto v_resetjp_1050_;
}
else
{
lean_dec(v_before_961_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1092_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1089_; 
v_isSharedCheck_1089_ = !lean_is_exclusive(v_after_962_);
if (v_isSharedCheck_1089_ == 0)
{
lean_object* v_unused_1090_; lean_object* v_unused_1091_; 
v_unused_1090_ = lean_ctor_get(v_after_962_, 1);
lean_dec(v_unused_1090_);
v_unused_1091_ = lean_ctor_get(v_after_962_, 0);
lean_dec(v_unused_1091_);
v___x_1054_ = v_after_962_;
v_isShared_1055_ = v_isSharedCheck_1089_;
goto v_resetjp_1053_;
}
else
{
lean_dec(v_after_962_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1089_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___f_1056_; lean_object* v___x_1057_; lean_object* v___x_1059_; 
lean_inc(v_pos_1024_);
lean_inc(v_pos_1018_);
v___f_1056_ = lean_alloc_closure((void*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1056_, 0, v_body_1021_);
lean_closure_set(v___f_1056_, 1, v_pos_1018_);
lean_closure_set(v___f_1056_, 2, v_body_1046_);
lean_closure_set(v___f_1056_, 3, v_pos_1024_);
v___x_1057_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1018_);
lean_inc_ref(v_binderType_1020_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 1, v___x_1057_);
lean_ctor_set(v___x_1054_, 0, v_binderType_1020_);
v___x_1059_ = v___x_1054_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_binderType_1020_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; lean_object* v___x_1062_; 
v___x_1060_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1024_);
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 1, v___x_1060_);
lean_ctor_set(v___x_1051_, 0, v_binderType_1045_);
v___x_1062_ = v___x_1051_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_binderType_1045_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v___x_1060_);
v___x_1062_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v___y_1063_; uint8_t v___y_1064_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1059_, v___x_1062_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
v___y_1063_ = _res.v0;
v___y_1064_ = _res.v1;
}
if (v___y_1064_ == 0)
{
uint8_t v___x_1065_; 
v___x_1065_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(v___y_1063_);
if (v___x_1065_ == 0)
{
lean_object* v_changesBefore_1066_; lean_object* v_changesAfter_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; lean_object* v___x_1071_; lean_object* v_changesBefore_1072_; lean_object* v_changesAfter_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1083_; 
lean_dec_ref(v___f_1056_);
lean_dec_ref(v_binderType_1020_);
lean_dec(v_binderName_1019_);
v_changesBefore_1066_ = lean_ctor_get(v___y_1063_, 0);
lean_inc(v_changesBefore_1066_);
v_changesAfter_1067_ = lean_ctor_get(v___y_1063_, 1);
lean_inc(v_changesAfter_1067_);
lean_dec(v___y_1063_);
v___x_1068_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1018_);
lean_dec(v_pos_1018_);
v___x_1069_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1024_);
lean_dec(v_pos_1024_);
v___x_1070_ = 0;
v___x_1071_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v___x_1068_, v___x_1069_, v___x_1070_);
v_changesBefore_1072_ = lean_ctor_get(v___x_1071_, 0);
v_changesAfter_1073_ = lean_ctor_get(v___x_1071_, 1);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_1071_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1075_ = v___x_1071_;
v_isShared_1076_ = v_isSharedCheck_1083_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_changesAfter_1073_);
lean_inc(v_changesBefore_1072_);
lean_dec(v___x_1071_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1083_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1080_; 
v___x_1077_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesBefore_1066_, v_changesBefore_1072_);
v___x_1078_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesAfter_1067_, v_changesAfter_1073_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 1, v___x_1078_);
lean_ctor_set(v___x_1075_, 0, v___x_1077_);
v___x_1080_ = v___x_1075_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_1077_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v___x_1078_);
v___x_1080_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
uint8_t v_tag_1081_; 
v_tag_1081_ = 0;
struct lean_results_1 _res = {v___x_1080_, v_tag_1081_};
return _res;
}
}
}
else
{
uint8_t v___x_1084_; 
lean_dec(v___y_1063_);
lean_dec(v_pos_1024_);
lean_dec(v_pos_1018_);
v___x_1084_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(v_binderName_1019_, v_binderInfo_1022_, v_binderType_1020_, v___f_1056_, v___x_1084_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
}
}
else
{
lean_dec_ref(v___f_1056_);
lean_dec(v_pos_1024_);
lean_dec_ref(v_binderType_1020_);
lean_dec(v_binderName_1019_);
lean_dec(v_pos_1018_);
struct lean_results_1 _res = {v___y_1063_, v___y_1064_};
return _res;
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
v___y_1026_ = v_a_963_;
v___y_1027_ = v_a_964_;
v___y_1028_ = v_a_965_;
v___y_1029_ = v_a_966_;
goto v___jp_1025_;
}
v___jp_1025_:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1030_ = l_Lean_Expr_getForallBinderNames(v_expr_1023_);
v___x_1031_ = l_Lean_Expr_getForallBinderNames(v_expr_1017_);
v___x_1032_ = l_List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0(v___x_1030_, v___x_1031_);
if (lean_obj_tag(v___x_1032_) == 1)
{
lean_object* v_val_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; uint8_t v___x_1036_; 
v_val_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_val_1033_);
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = l_List_lengthTR___redArg(v_val_1033_);
v___x_1035_ = lean_unsigned_to_nat(0u);
v___x_1036_ = lean_nat_dec_eq(v___x_1034_, v___x_1035_);
lean_dec(v___x_1034_);
if (v___x_1036_ == 0)
{
lean_inc(v_pos_1018_);
lean_inc_ref(v_expr_1017_);
v___y_994_ = v_expr_1017_;
v___y_995_ = v_val_1033_;
v___y_996_ = v_pos_1018_;
v___y_997_ = v___y_1026_;
v___y_998_ = v___y_1027_;
v___y_999_ = v___y_1028_;
v___y_1000_ = v___y_1029_;
goto v___jp_993_;
}
else
{
lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v___x_1037_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1, &l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_1037_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_dec(v___y_1038_);
lean_inc(v_pos_1018_);
lean_inc_ref(v_expr_1017_);
v___y_994_ = v_expr_1017_;
v___y_995_ = v_val_1033_;
v___y_996_ = v_pos_1018_;
v___y_997_ = v___y_1026_;
v___y_998_ = v___y_1027_;
v___y_999_ = v___y_1028_;
v___y_1000_ = v___y_1029_;
goto v___jp_993_;
}
else
{
uint8_t v_tag_1040_; 
lean_dec(v_val_1033_);
lean_dec_ref(v_after_962_);
lean_dec_ref(v_before_961_);
v_tag_1040_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1040_};
return _res;
}
}
}
else
{
uint8_t v___x_1041_; lean_object* v___x_1042_; uint8_t v_tag_1043_; 
lean_dec(v___x_1032_);
v___x_1041_ = 0;
v___x_1042_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_961_, v_after_962_, v___x_1041_);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1042_, v_tag_1043_};
return _res;
}
}
}
else
{
lean_object* v___x_1095_; uint8_t v_tag_1096_; 
lean_dec_ref(v_after_962_);
lean_dec_ref(v_before_961_);
v___x_1095_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v_tag_1096_ = 0;
struct lean_results_1 _res = {v___x_1095_, v_tag_1096_};
return _res;
}
v___jp_968_:
{
lean_object* v___x_975_; lean_object* v___y_976_; uint8_t v___y_977_; 
v___x_975_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(v___y_971_, v_before_961_, v___x_975_, v_a_974_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
lean_dec(v___y_971_);
struct lean_results_1 _res = {v___y_976_, v___y_977_};
return _res;
}
v___jp_978_:
{
uint8_t v___x_987_; 
v___x_987_ = l_Lean_Exception_isInterrupt(v_a_986_);
if (v___x_987_ == 0)
{
uint8_t v___x_988_; 
v___x_988_ = l_Lean_Exception_isRuntime(v_a_986_);
if (v___x_988_ == 0)
{
lean_object* v___y_989_; uint8_t v___y_990_; 
lean_dec_ref(v___y_985_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_983_, v___y_984_, v___y_982_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
if (v___y_990_ == 0)
{
lean_object* v___x_991_; 
lean_dec(v___y_989_);
v___x_991_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v___y_969_ = v___y_979_;
v___y_970_ = v___y_980_;
v___y_971_ = v___y_981_;
v___y_972_ = v___y_982_;
v___y_973_ = v___y_984_;
v_a_974_ = v___x_991_;
goto v___jp_968_;
}
else
{
uint8_t v_tag_992_; 
lean_dec(v___y_981_);
lean_dec_ref(v_before_961_);
v_tag_992_ = 1;
struct lean_results_1 _res = {v___y_989_, v_tag_992_};
return _res;
}
}
else
{
lean_dec_ref(v___y_983_);
lean_dec(v___y_981_);
lean_dec_ref(v_before_961_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_985_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_985_);
lean_dec_ref(v___y_985_);
return _res;
}
}
else
{
lean_dec_ref(v_a_986_);
lean_dec_ref(v___y_983_);
lean_dec(v___y_981_);
lean_dec_ref(v_before_961_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_985_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_985_);
lean_dec_ref(v___y_985_);
return _res;
}
}
v___jp_993_:
{
lean_object* v___x_1001_; lean_object* v_body_u2080_1002_; lean_object* v___x_1003_; lean_object* v___y_1004_; uint8_t v___y_1005_; 
v___x_1001_ = l_List_lengthTR___redArg(v___y_995_);
lean_inc(v___x_1001_);
v_body_u2080_1002_ = l_Lean_Expr_getForallBodyMaxDepth(v___x_1001_, v___y_994_);
lean_dec_ref(v___y_994_);
v___x_1003_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_998_, v___y_1000_);
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
if (v___y_1005_ == 0)
{
lean_object* v___y_1006_; uint8_t v___y_1007_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(v___y_995_, v___x_1003_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1006_ = _res.v0;
v___y_1007_ = _res.v1;
}
if (v___y_1007_ == 0)
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1008_ = lean_array_mk(v___y_1006_);
v___x_1009_ = lean_expr_instantiate_rev(v_body_u2080_1002_, v___x_1008_);
lean_dec_ref(v___x_1008_);
lean_dec_ref(v_body_u2080_1002_);
lean_inc(v___x_1001_);
v___x_1010_ = l_Lean_SubExpr_Pos_pushNthBindingBody(v___x_1001_, v___y_996_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1011_, v_after_962_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___x_1012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1012_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_1012_) == 0)
{
lean_object* v_a_1013_; 
lean_dec(v___y_1004_);
v_a_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_a_1013_);
lean_dec_ref_known(v___x_1012_, 1);
v___y_969_ = v___y_997_;
v___y_970_ = v___y_999_;
v___y_971_ = v___x_1001_;
v___y_972_ = v___y_1000_;
v___y_973_ = v___y_998_;
v_a_974_ = v_a_1013_;
goto v___jp_968_;
}
else
{
lean_object* v_a_1014_; 
v_a_1014_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_a_1014_);
v___y_979_ = v___y_997_;
v___y_980_ = v___y_999_;
v___y_981_ = v___x_1001_;
v___y_982_ = v___y_1000_;
v___y_983_ = v___y_1004_;
v___y_984_ = v___y_998_;
v___y_985_ = v___x_1012_;
v_a_986_ = v_a_1014_;
goto v___jp_978_;
}
}
else
{
lean_object* v___x_1015_; 
lean_dec_ref(v_body_u2080_1002_);
lean_dec(v___y_996_);
lean_dec_ref(v_after_962_);
lean_inc(v___y_1006_);
v___x_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1015_, 0, v___y_1006_);
v___y_979_ = v___y_997_;
v___y_980_ = v___y_999_;
v___y_981_ = v___x_1001_;
v___y_982_ = v___y_1000_;
v___y_983_ = v___y_1004_;
v___y_984_ = v___y_998_;
v___y_985_ = v___x_1015_;
v_a_986_ = v___y_1006_;
goto v___jp_978_;
}
}
else
{
uint8_t v_tag_1016_; 
lean_dec_ref(v_body_u2080_1002_);
lean_dec(v___x_1001_);
lean_dec(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v_after_962_);
lean_dec_ref(v_before_961_);
v_tag_1016_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1016_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(lean_object* v_before_1097_, lean_object* v_after_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v_fst_1115_; lean_object* v_snd_1116_; lean_object* v_expr_1143_; lean_object* v_pos_1144_; lean_object* v_fst_1146_; lean_object* v_snd_1147_; lean_object* v_expr_1153_; lean_object* v_pos_1154_; lean_object* v_e_u2081_1156_; lean_object* v___y_1157_; lean_object* v___y_1158_; lean_object* v___y_1159_; lean_object* v___y_1160_; uint8_t v___x_1164_; 
v_expr_1143_ = lean_ctor_get(v_before_1097_, 0);
v_pos_1144_ = lean_ctor_get(v_before_1097_, 1);
v_expr_1153_ = lean_ctor_get(v_after_1098_, 0);
v_pos_1154_ = lean_ctor_get(v_after_1098_, 1);
v___x_1164_ = lean_expr_eqv(v_expr_1143_, v_expr_1153_);
if (v___x_1164_ == 0)
{
switch(lean_ptr_tag(v_expr_1143_))
{
case 10:
{
lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1174_; 
lean_inc_ref(v_expr_1143_);
lean_inc(v_pos_1144_);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_before_1097_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; lean_object* v_unused_1176_; 
v_unused_1175_ = lean_ctor_get(v_before_1097_, 1);
lean_dec(v_unused_1175_);
v_unused_1176_ = lean_ctor_get(v_before_1097_, 0);
lean_dec(v_unused_1176_);
v___x_1166_ = v_before_1097_;
v_isShared_1167_ = v_isSharedCheck_1174_;
goto v_resetjp_1165_;
}
else
{
lean_dec(v_before_1097_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1174_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v_expr_1168_; lean_object* v___x_1170_; 
v_expr_1168_ = lean_ctor_get(v_expr_1143_, 1);
lean_inc_ref(v_expr_1168_);
lean_dec_ref_known(v_expr_1143_, 2);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 0, v_expr_1168_);
v___x_1170_ = v___x_1166_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v_expr_1168_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v_pos_1144_);
v___x_1170_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
v_before_1097_ = v___x_1170_;
goto _start;
}
}
}
case 5:
{
switch(lean_ptr_tag(v_expr_1153_))
{
case 10:
{
lean_object* v_expr_1177_; 
lean_inc_ref(v_expr_1153_);
lean_inc(v_pos_1154_);
lean_dec_ref(v_after_1098_);
v_expr_1177_ = lean_ctor_get(v_expr_1153_, 1);
lean_inc_ref(v_expr_1177_);
lean_dec_ref_known(v_expr_1153_, 2);
v_e_u2081_1156_ = v_expr_1177_;
v___y_1157_ = v_a_1099_;
v___y_1158_ = v_a_1100_;
v___y_1159_ = v_a_1101_;
v___y_1160_ = v_a_1102_;
goto v___jp_1155_;
}
case 5:
{
lean_object* v___x_1178_; uint8_t v___x_1179_; 
v___x_1178_ = l_Lean_Expr_getAppFn(v_expr_1153_);
v___x_1179_ = l_Lean_Expr_isApp(v_expr_1153_);
if (v___x_1179_ == 0)
{
lean_object* v___x_1180_; 
v___x_1180_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0));
v_fst_1146_ = v___x_1178_;
v_snd_1147_ = v___x_1180_;
goto v___jp_1145_;
}
else
{
lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1181_ = l_Lean_Expr_getAppNumArgs(v_expr_1153_);
v___x_1182_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1181_, v_expr_1153_);
lean_dec(v___x_1181_);
v_fst_1146_ = v___x_1178_;
v_snd_1147_ = v___x_1182_;
goto v___jp_1145_;
}
}
default: 
{
goto v___jp_1104_;
}
}
}
case 7:
{
if (lean_ptr_tag(v_expr_1153_) == 10)
{
lean_object* v_expr_1183_; 
lean_inc_ref(v_expr_1153_);
lean_inc(v_pos_1154_);
lean_dec_ref(v_after_1098_);
v_expr_1183_ = lean_ctor_get(v_expr_1153_, 1);
lean_inc_ref(v_expr_1183_);
lean_dec_ref_known(v_expr_1153_, 2);
v_e_u2081_1156_ = v_expr_1183_;
v___y_1157_ = v_a_1099_;
v___y_1158_ = v_a_1100_;
v___y_1159_ = v_a_1101_;
v___y_1160_ = v_a_1102_;
goto v___jp_1155_;
}
else
{
return l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(v_before_1097_, v_after_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
}
}
case 6:
{
switch(lean_ptr_tag(v_expr_1153_))
{
case 10:
{
lean_object* v_expr_1186_; 
lean_inc_ref(v_expr_1153_);
lean_inc(v_pos_1154_);
lean_dec_ref(v_after_1098_);
v_expr_1186_ = lean_ctor_get(v_expr_1153_, 1);
lean_inc_ref(v_expr_1186_);
lean_dec_ref_known(v_expr_1153_, 2);
v_e_u2081_1156_ = v_expr_1186_;
v___y_1157_ = v_a_1099_;
v___y_1158_ = v_a_1100_;
v___y_1159_ = v_a_1101_;
v___y_1160_ = v_a_1102_;
goto v___jp_1155_;
}
case 6:
{
lean_object* v_binderName_1187_; lean_object* v_binderType_1188_; lean_object* v_body_1189_; uint8_t v_binderInfo_1190_; lean_object* v_binderName_1191_; lean_object* v_binderType_1192_; lean_object* v_body_1193_; uint8_t v_binderInfo_1194_; uint8_t v___x_1195_; 
v_binderName_1187_ = lean_ctor_get(v_expr_1143_, 0);
v_binderType_1188_ = lean_ctor_get(v_expr_1143_, 1);
v_body_1189_ = lean_ctor_get(v_expr_1143_, 2);
v_binderInfo_1190_ = lean_ctor_get_uint8(v_expr_1143_, sizeof(void*)*3 + 8);
v_binderName_1191_ = lean_ctor_get(v_expr_1153_, 0);
v_binderType_1192_ = lean_ctor_get(v_expr_1153_, 1);
v_body_1193_ = lean_ctor_get(v_expr_1153_, 2);
v_binderInfo_1194_ = lean_ctor_get_uint8(v_expr_1153_, sizeof(void*)*3 + 8);
v___x_1195_ = lean_name_eq(v_binderName_1187_, v_binderName_1191_);
if (v___x_1195_ == 0)
{
goto v___jp_1135_;
}
else
{
uint8_t v___x_1196_; 
v___x_1196_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1190_, v_binderInfo_1194_);
if (v___x_1196_ == 0)
{
goto v___jp_1135_;
}
else
{
lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1241_; 
lean_inc_ref(v_body_1193_);
lean_inc_ref(v_binderType_1192_);
lean_inc_ref(v_body_1189_);
lean_inc_ref(v_binderType_1188_);
lean_inc(v_pos_1154_);
lean_inc(v_pos_1144_);
v_isSharedCheck_1241_ = !lean_is_exclusive(v_before_1097_);
if (v_isSharedCheck_1241_ == 0)
{
lean_object* v_unused_1242_; lean_object* v_unused_1243_; 
v_unused_1242_ = lean_ctor_get(v_before_1097_, 1);
lean_dec(v_unused_1242_);
v_unused_1243_ = lean_ctor_get(v_before_1097_, 0);
lean_dec(v_unused_1243_);
v___x_1198_ = v_before_1097_;
v_isShared_1199_ = v_isSharedCheck_1241_;
goto v_resetjp_1197_;
}
else
{
lean_dec(v_before_1097_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1241_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1238_; 
v_isSharedCheck_1238_ = !lean_is_exclusive(v_after_1098_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; lean_object* v_unused_1240_; 
v_unused_1239_ = lean_ctor_get(v_after_1098_, 1);
lean_dec(v_unused_1239_);
v_unused_1240_ = lean_ctor_get(v_after_1098_, 0);
lean_dec(v_unused_1240_);
v___x_1201_ = v_after_1098_;
v_isShared_1202_ = v_isSharedCheck_1238_;
goto v_resetjp_1200_;
}
else
{
lean_dec(v_after_1098_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1238_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1203_; lean_object* v___x_1205_; 
v___x_1203_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1144_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 1, v___x_1203_);
lean_ctor_set(v___x_1201_, 0, v_binderType_1188_);
v___x_1205_ = v___x_1201_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_binderType_1188_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v___x_1203_);
v___x_1205_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
lean_object* v___x_1206_; lean_object* v___x_1208_; 
v___x_1206_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1154_);
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 1, v___x_1206_);
lean_ctor_set(v___x_1198_, 0, v_binderType_1192_);
v___x_1208_ = v___x_1198_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_binderType_1192_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v___x_1206_);
v___x_1208_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___y_1209_; uint8_t v___y_1210_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1205_, v___x_1208_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
uint8_t v___x_1211_; 
v___x_1211_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(v___y_1209_);
if (v___x_1211_ == 0)
{
lean_object* v_changesBefore_1212_; lean_object* v_changesAfter_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; lean_object* v___x_1217_; lean_object* v_changesBefore_1218_; lean_object* v_changesAfter_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1229_; 
lean_dec_ref(v_body_1193_);
lean_dec_ref(v_body_1189_);
v_changesBefore_1212_ = lean_ctor_get(v___y_1209_, 0);
lean_inc(v_changesBefore_1212_);
v_changesAfter_1213_ = lean_ctor_get(v___y_1209_, 1);
lean_inc(v_changesAfter_1213_);
lean_dec(v___y_1209_);
v___x_1214_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1144_);
lean_dec(v_pos_1144_);
v___x_1215_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1154_);
lean_dec(v_pos_1154_);
v___x_1216_ = 0;
v___x_1217_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v___x_1214_, v___x_1215_, v___x_1216_);
v_changesBefore_1218_ = lean_ctor_get(v___x_1217_, 0);
v_changesAfter_1219_ = lean_ctor_get(v___x_1217_, 1);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1217_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1221_ = v___x_1217_;
v_isShared_1222_ = v_isSharedCheck_1229_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_changesAfter_1219_);
lean_inc(v_changesBefore_1218_);
lean_dec(v___x_1217_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1229_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1226_; 
v___x_1223_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesBefore_1212_, v_changesBefore_1218_);
v___x_1224_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesAfter_1213_, v_changesAfter_1219_);
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 1, v___x_1224_);
lean_ctor_set(v___x_1221_, 0, v___x_1223_);
v___x_1226_ = v___x_1221_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v___x_1223_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v___x_1224_);
v___x_1226_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
uint8_t v_tag_1227_; 
v_tag_1227_ = 0;
struct lean_results_1 _res = {v___x_1226_, v_tag_1227_};
return _res;
}
}
}
else
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
lean_dec(v___y_1209_);
v___x_1230_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1144_);
lean_dec(v_pos_1144_);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v_body_1189_);
lean_ctor_set(v___x_1231_, 1, v___x_1230_);
v___x_1232_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1154_);
lean_dec(v_pos_1154_);
v___x_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1233_, 0, v_body_1193_);
lean_ctor_set(v___x_1233_, 1, v___x_1232_);
v_before_1097_ = v___x_1231_;
v_after_1098_ = v___x_1233_;
goto _start;
}
}
else
{
lean_dec_ref(v_body_1193_);
lean_dec_ref(v_body_1189_);
lean_dec(v_pos_1154_);
lean_dec(v_pos_1144_);
struct lean_results_1 _res = {v___y_1209_, v___y_1210_};
return _res;
}
}
}
}
}
}
}
}
default: 
{
goto v___jp_1104_;
}
}
}
case 11:
{
switch(lean_ptr_tag(v_expr_1153_))
{
case 10:
{
lean_object* v_expr_1244_; 
lean_inc_ref(v_expr_1153_);
lean_inc(v_pos_1154_);
lean_dec_ref(v_after_1098_);
v_expr_1244_ = lean_ctor_get(v_expr_1153_, 1);
lean_inc_ref(v_expr_1244_);
lean_dec_ref_known(v_expr_1153_, 2);
v_e_u2081_1156_ = v_expr_1244_;
v___y_1157_ = v_a_1099_;
v___y_1158_ = v_a_1100_;
v___y_1159_ = v_a_1101_;
v___y_1160_ = v_a_1102_;
goto v___jp_1155_;
}
case 11:
{
lean_object* v_typeName_1245_; lean_object* v_idx_1246_; lean_object* v_struct_1247_; lean_object* v_typeName_1248_; lean_object* v_idx_1249_; lean_object* v_struct_1250_; uint8_t v___x_1251_; 
v_typeName_1245_ = lean_ctor_get(v_expr_1143_, 0);
v_idx_1246_ = lean_ctor_get(v_expr_1143_, 1);
v_struct_1247_ = lean_ctor_get(v_expr_1143_, 2);
v_typeName_1248_ = lean_ctor_get(v_expr_1153_, 0);
v_idx_1249_ = lean_ctor_get(v_expr_1153_, 1);
v_struct_1250_ = lean_ctor_get(v_expr_1153_, 2);
v___x_1251_ = lean_name_eq(v_typeName_1245_, v_typeName_1248_);
if (v___x_1251_ == 0)
{
goto v___jp_1139_;
}
else
{
uint8_t v___x_1252_; 
v___x_1252_ = lean_nat_dec_eq(v_idx_1246_, v_idx_1249_);
if (v___x_1252_ == 0)
{
goto v___jp_1139_;
}
else
{
lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1272_; 
lean_inc_ref(v_struct_1250_);
lean_inc_ref(v_struct_1247_);
lean_inc(v_pos_1154_);
lean_inc(v_pos_1144_);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_before_1097_);
if (v_isSharedCheck_1272_ == 0)
{
lean_object* v_unused_1273_; lean_object* v_unused_1274_; 
v_unused_1273_ = lean_ctor_get(v_before_1097_, 1);
lean_dec(v_unused_1273_);
v_unused_1274_ = lean_ctor_get(v_before_1097_, 0);
lean_dec(v_unused_1274_);
v___x_1254_ = v_before_1097_;
v_isShared_1255_ = v_isSharedCheck_1272_;
goto v_resetjp_1253_;
}
else
{
lean_dec(v_before_1097_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1272_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1269_; 
v_isSharedCheck_1269_ = !lean_is_exclusive(v_after_1098_);
if (v_isSharedCheck_1269_ == 0)
{
lean_object* v_unused_1270_; lean_object* v_unused_1271_; 
v_unused_1270_ = lean_ctor_get(v_after_1098_, 1);
lean_dec(v_unused_1270_);
v_unused_1271_ = lean_ctor_get(v_after_1098_, 0);
lean_dec(v_unused_1271_);
v___x_1257_ = v_after_1098_;
v_isShared_1258_ = v_isSharedCheck_1269_;
goto v_resetjp_1256_;
}
else
{
lean_dec(v_after_1098_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1269_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1259_; lean_object* v___x_1261_; 
v___x_1259_ = l_Lean_SubExpr_Pos_pushProj(v_pos_1144_);
lean_dec(v_pos_1144_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v___x_1259_);
lean_ctor_set(v___x_1257_, 0, v_struct_1247_);
v___x_1261_ = v___x_1257_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_struct_1247_);
lean_ctor_set(v_reuseFailAlloc_1268_, 1, v___x_1259_);
v___x_1261_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
lean_object* v___x_1262_; lean_object* v___x_1264_; 
v___x_1262_ = l_Lean_SubExpr_Pos_pushProj(v_pos_1154_);
lean_dec(v_pos_1154_);
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 1, v___x_1262_);
lean_ctor_set(v___x_1254_, 0, v_struct_1250_);
v___x_1264_ = v___x_1254_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_struct_1250_);
lean_ctor_set(v_reuseFailAlloc_1267_, 1, v___x_1262_);
v___x_1264_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
v_before_1097_ = v___x_1261_;
v_after_1098_ = v___x_1264_;
goto _start;
}
}
}
}
}
}
}
default: 
{
goto v___jp_1104_;
}
}
}
default: 
{
if (lean_ptr_tag(v_expr_1153_) == 10)
{
lean_object* v_expr_1275_; 
lean_inc_ref(v_expr_1153_);
lean_inc(v_pos_1154_);
lean_dec_ref(v_after_1098_);
v_expr_1275_ = lean_ctor_get(v_expr_1153_, 1);
lean_inc_ref(v_expr_1275_);
lean_dec_ref_known(v_expr_1153_, 2);
v_e_u2081_1156_ = v_expr_1275_;
v___y_1157_ = v_a_1099_;
v___y_1158_ = v_a_1100_;
v___y_1159_ = v_a_1101_;
v___y_1160_ = v_a_1102_;
goto v___jp_1155_;
}
else
{
goto v___jp_1104_;
}
}
}
}
else
{
lean_object* v___x_1276_; uint8_t v_tag_1277_; 
lean_dec_ref(v_after_1098_);
lean_dec_ref(v_before_1097_);
v___x_1276_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v_tag_1277_ = 0;
struct lean_results_1 _res = {v___x_1276_, v_tag_1277_};
return _res;
}
v___jp_1104_:
{
uint8_t v___x_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v___x_1105_ = 0;
v___x_1106_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1097_, v_after_1098_, v___x_1105_);
v_tag_1107_ = 0;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
v___jp_1108_:
{
uint8_t v___x_1109_; lean_object* v___x_1110_; uint8_t v_tag_1111_; 
v___x_1109_ = 0;
v___x_1110_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1097_, v_after_1098_, v___x_1109_);
v_tag_1111_ = 0;
struct lean_results_1 _res = {v___x_1110_, v_tag_1111_};
return _res;
}
v___jp_1112_:
{
uint8_t v___x_1117_; 
v___x_1117_ = lean_expr_eqv(v___y_1114_, v_fst_1115_);
lean_dec_ref(v_fst_1115_);
lean_dec_ref(v___y_1114_);
if (v___x_1117_ == 0)
{
lean_dec_ref(v_snd_1116_);
lean_dec_ref(v___y_1113_);
goto v___jp_1108_;
}
else
{
lean_object* v___x_1118_; lean_object* v___x_1119_; uint8_t v___x_1120_; 
v___x_1118_ = lean_array_get_size(v___y_1113_);
v___x_1119_ = lean_array_get_size(v_snd_1116_);
v___x_1120_ = lean_nat_dec_eq(v___x_1118_, v___x_1119_);
if (v___x_1120_ == 0)
{
lean_dec_ref(v_snd_1116_);
lean_dec_ref(v___y_1113_);
goto v___jp_1108_;
}
else
{
lean_object* v_args_1121_; size_t v_sz_1122_; size_t v___x_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
v_args_1121_ = l_Array_zip___redArg(v___y_1113_, v_snd_1116_);
lean_dec_ref(v_snd_1116_);
v_sz_1122_ = lean_array_size(v_args_1121_);
v___x_1123_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(v___y_1113_, v_before_1097_, v_after_1098_, v_sz_1122_, v___x_1123_, v_args_1121_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
lean_dec_ref(v_after_1098_);
lean_dec_ref(v_before_1097_);
lean_dec_ref(v___y_1113_);
if (v___y_1125_ == 0)
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1126_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v___x_1127_ = lean_unsigned_to_nat(0u);
v___x_1128_ = lean_array_get_size(v___y_1124_);
v___x_1129_ = lean_nat_dec_lt(v___x_1127_, v___x_1128_);
if (v___x_1129_ == 0)
{
uint8_t v_tag_1130_; 
lean_dec(v___y_1124_);
v_tag_1130_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1130_};
return _res;
}
else
{
size_t v___x_1131_; lean_object* v___x_1132_; uint8_t v_tag_1133_; 
v___x_1131_ = lean_usize_of_nat(v___x_1128_);
v___x_1132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(v___y_1124_, v___x_1123_, v___x_1131_, v___x_1126_);
lean_dec(v___y_1124_);
v_tag_1133_ = 0;
struct lean_results_1 _res = {v___x_1132_, v_tag_1133_};
return _res;
}
}
else
{
uint8_t v_tag_1134_; 
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_1124_, v_tag_1134_};
return _res;
}
}
}
}
v___jp_1135_:
{
uint8_t v___x_1136_; lean_object* v___x_1137_; uint8_t v_tag_1138_; 
v___x_1136_ = 0;
v___x_1137_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1097_, v_after_1098_, v___x_1136_);
v_tag_1138_ = 0;
struct lean_results_1 _res = {v___x_1137_, v_tag_1138_};
return _res;
}
v___jp_1139_:
{
uint8_t v___x_1140_; lean_object* v___x_1141_; uint8_t v_tag_1142_; 
v___x_1140_ = 0;
v___x_1141_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1097_, v_after_1098_, v___x_1140_);
v_tag_1142_ = 0;
struct lean_results_1 _res = {v___x_1141_, v_tag_1142_};
return _res;
}
v___jp_1145_:
{
lean_object* v___x_1148_; uint8_t v___x_1149_; 
v___x_1148_ = l_Lean_Expr_getAppFn(v_expr_1143_);
v___x_1149_ = l_Lean_Expr_isApp(v_expr_1143_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; 
v___x_1150_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0));
v___y_1113_ = v_snd_1147_;
v___y_1114_ = v_fst_1146_;
v_fst_1115_ = v___x_1148_;
v_snd_1116_ = v___x_1150_;
goto v___jp_1112_;
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = l_Lean_Expr_getAppNumArgs(v_expr_1143_);
v___x_1152_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1151_, v_expr_1143_);
lean_dec(v___x_1151_);
v___y_1113_ = v_snd_1147_;
v___y_1114_ = v_fst_1146_;
v_fst_1115_ = v___x_1148_;
v_snd_1116_ = v___x_1152_;
goto v___jp_1112_;
}
}
v___jp_1155_:
{
lean_object* v___x_1161_; 
v___x_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1161_, 0, v_e_u2081_1156_);
lean_ctor_set(v___x_1161_, 1, v_pos_1154_);
v_after_1098_ = v___x_1161_;
v_a_1099_ = v___y_1157_;
v_a_1100_ = v___y_1158_;
v_a_1101_ = v___y_1159_;
v_a_1102_ = v___y_1160_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0(lean_object* v_body_1278_, lean_object* v_pos_1279_, lean_object* v_body_1280_, lean_object* v_pos_1281_, lean_object* v_x_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1288_ = lean_expr_instantiate1(v_body_1278_, v_x_1282_);
v___x_1289_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1279_);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lean_expr_instantiate1(v_body_1280_, v_x_1282_);
v___x_1292_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1281_);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1291_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
return l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1290_, v___x_1293_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg___boxed(lean_object* v_snd_1296_, lean_object* v_before_1297_, lean_object* v_after_1298_, lean_object* v_sz_1299_, lean_object* v_i_1300_, lean_object* v_bs_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
size_t v_sz_boxed_1307_; size_t v_i_boxed_1308_; lean_object* v_res_1309_; 
v_sz_boxed_1307_ = lean_unbox_usize(v_sz_1299_);
lean_dec(v_sz_1299_);
v_i_boxed_1308_ = lean_unbox_usize(v_i_1300_);
lean_dec(v_i_1300_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(v_snd_1296_, v_before_1297_, v_after_1298_, v_sz_boxed_1307_, v_i_boxed_1308_, v_bs_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v_res_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1309_, 0, _res.v0);
}
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec_ref(v_after_1298_);
lean_dec_ref(v_before_1297_);
lean_dec_ref(v_snd_1296_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___boxed(lean_object* v_before_1310_, lean_object* v_after_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v_res_1317_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(v_before_1310_, v_after_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_);
v_res_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1317_, 0, _res.v0);
}
lean_dec(v_a_1315_);
lean_dec_ref(v_a_1314_);
lean_dec(v_a_1313_);
lean_dec_ref(v_a_1312_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___boxed(lean_object* v_before_1318_, lean_object* v_after_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v_res_1325_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v_before_1318_, v_after_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_a_1320_);
return v_res_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1(lean_object* v_upperBound_1326_, lean_object* v_before_1327_, lean_object* v_inst_1328_, lean_object* v_R_1329_, lean_object* v_a_1330_, lean_object* v_b_1331_, lean_object* v_c_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(v_upperBound_1326_, v_before_1327_, v_a_1330_, v_b_1331_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___boxed(lean_object* v_upperBound_1340_, lean_object* v_before_1341_, lean_object* v_inst_1342_, lean_object* v_R_1343_, lean_object* v_a_1344_, lean_object* v_b_1345_, lean_object* v_c_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v_res_1352_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1(v_upperBound_1340_, v_before_1341_, v_inst_1342_, v_R_1343_, v_a_1344_, v_b_1345_, v_c_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
v_res_1352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1352_, 0, _res.v0);
}
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec(v___y_1348_);
lean_dec_ref(v___y_1347_);
lean_dec(v_upperBound_1340_);
return v_res_1352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3(lean_object* v_00_u03b1_1353_, lean_object* v_msg_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v_msg_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___boxed(lean_object* v_00_u03b1_1362_, lean_object* v_msg_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3(v_00_u03b1_1362_, v_msg_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4(uint8_t v_b_u2082_1370_, lean_object* v_k_1371_, lean_object* v_t_1372_, lean_object* v_hl_1373_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_1370_, v_k_1371_, v_t_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___boxed(lean_object* v_b_u2082_1375_, lean_object* v_k_1376_, lean_object* v_t_1377_, lean_object* v_hl_1378_){
_start:
{
uint8_t v_b_u2082_boxed_1379_; lean_object* v_res_1380_; 
v_b_u2082_boxed_1379_ = lean_unbox(v_b_u2082_1375_);
v_res_1380_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4(v_b_u2082_boxed_1379_, v_k_1376_, v_t_1377_, v_hl_1378_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5(lean_object* v_init_1381_, lean_object* v_t_1382_){
_start:
{
lean_object* v___x_1383_; 
v___x_1383_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_init_1381_, v_t_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8(lean_object* v_snd_1384_, lean_object* v_before_1385_, lean_object* v_after_1386_, lean_object* v_as_1387_, size_t v_sz_1388_, size_t v_i_1389_, lean_object* v_bs_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(v_snd_1384_, v_before_1385_, v_after_1386_, v_sz_1388_, v_i_1389_, v_bs_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___boxed(lean_object* v_snd_1398_, lean_object* v_before_1399_, lean_object* v_after_1400_, lean_object* v_as_1401_, lean_object* v_sz_1402_, lean_object* v_i_1403_, lean_object* v_bs_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
size_t v_sz_boxed_1410_; size_t v_i_boxed_1411_; lean_object* v_res_1412_; 
v_sz_boxed_1410_ = lean_unbox_usize(v_sz_1402_);
lean_dec(v_sz_1402_);
v_i_boxed_1411_ = lean_unbox_usize(v_i_1403_);
lean_dec(v_i_1403_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8(v_snd_1398_, v_before_1399_, v_after_1400_, v_as_1401_, v_sz_boxed_1410_, v_i_boxed_1411_, v_bs_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v_res_1412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1412_, 0, _res.v0);
}
lean_dec(v___y_1408_);
lean_dec_ref(v___y_1407_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec_ref(v_as_1401_);
lean_dec_ref(v_after_1400_);
lean_dec_ref(v_before_1399_);
lean_dec_ref(v_snd_1398_);
return v_res_1412_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(lean_object* v_e_u2080_1413_, lean_object* v_e_u2081_1414_, uint8_t v_useAfter_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v___x_1421_; lean_object* v_s_u2080_1422_; lean_object* v_s_u2081_1423_; 
v___x_1421_ = l_Lean_SubExpr_Pos_root;
v_s_u2080_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_u2080_1422_, 0, v_e_u2080_1413_);
lean_ctor_set(v_s_u2080_1422_, 1, v___x_1421_);
v_s_u2081_1423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_u2081_1423_, 0, v_e_u2081_1414_);
lean_ctor_set(v_s_u2081_1423_, 1, v___x_1421_);
if (v_useAfter_1415_ == 0)
{
return l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v_s_u2081_1423_, v_s_u2080_1422_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_);
}
else
{
return l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v_s_u2080_1422_, v_s_u2081_1423_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff___boxed(lean_object* v_e_u2080_1428_, lean_object* v_e_u2081_1429_, lean_object* v_useAfter_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_){
_start:
{
uint8_t v_useAfter_boxed_1436_; lean_object* v_res_1437_; 
v_useAfter_boxed_1436_ = lean_unbox(v_useAfter_1430_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(v_e_u2080_1428_, v_e_u2081_1429_, v_useAfter_boxed_1436_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_);
v_res_1437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1437_, 0, _res.v0);
}
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
return v_res_1437_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0(uint8_t v_useAfter_1438_, lean_object* v_info_1439_, uint8_t v_d_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
uint8_t v___x_1446_; lean_object* v___x_1447_; uint8_t v_tag_1448_; 
v___x_1446_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(v_useAfter_1438_, v_d_1440_);
v___x_1447_ = l_Lean_Widget_SubexprInfo_withDiffTag(v___x_1446_, v_info_1439_);
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___x_1447_, v_tag_1448_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0___boxed(lean_object* v_useAfter_1449_, lean_object* v_info_1450_, lean_object* v_d_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
uint8_t v_useAfter_boxed_1457_; uint8_t v_d_boxed_1458_; lean_object* v_res_1459_; 
v_useAfter_boxed_1457_ = lean_unbox(v_useAfter_1449_);
v_d_boxed_1458_ = lean_unbox(v_d_1451_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0(v_useAfter_boxed_1457_, v_info_1450_, v_d_boxed_1458_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
v_res_1459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1459_, 0, _res.v0);
}
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
return v_res_1459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(lean_object* v_f_1460_, lean_object* v_x_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
switch(lean_ptr_tag(v_x_1461_))
{
case 0:
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1475_; 
lean_dec_ref(v_f_1460_);
v_a_1467_ = lean_ctor_get(v_x_1461_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_x_1461_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1469_ = v_x_1461_;
v_isShared_1470_ = v_isSharedCheck_1475_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v_x_1461_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1475_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
uint8_t v_tag_1473_; 
v_tag_1473_ = 0;
struct lean_results_1 _res = {v___x_1472_, v_tag_1473_};
return _res;
}
}
}
case 1:
{
lean_object* v_a_1476_; lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1489_; 
v_a_1476_ = lean_ctor_get(v_x_1461_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_x_1461_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1478_ = v_x_1461_;
v_isShared_1479_ = v_isSharedCheck_1489_;
goto v_resetjp_1477_;
}
else
{
lean_inc(v_a_1476_);
lean_dec(v_x_1461_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1489_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
size_t v_sz_1480_; size_t v___x_1481_; lean_object* v___y_1482_; uint8_t v___y_1483_; 
v_sz_1480_ = lean_array_size(v_a_1476_);
v___x_1481_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(v_f_1460_, v_sz_1480_, v___x_1481_, v_a_1476_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
if (v___y_1483_ == 0)
{
lean_object* v___x_1485_; 
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 0, v___y_1482_);
v___x_1485_ = v___x_1478_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___y_1482_);
v___x_1485_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
uint8_t v_tag_1486_; 
v_tag_1486_ = 0;
struct lean_results_1 _res = {v___x_1485_, v_tag_1486_};
return _res;
}
}
else
{
uint8_t v_tag_1488_; 
lean_del_object(v___x_1478_);
v_tag_1488_ = 1;
struct lean_results_1 _res = {v___y_1482_, v_tag_1488_};
return _res;
}
}
}
case 2:
{
lean_object* v_a_1490_; lean_object* v_a_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1505_; 
v_a_1490_ = lean_ctor_get(v_x_1461_, 0);
v_a_1491_ = lean_ctor_get(v_x_1461_, 1);
v_isSharedCheck_1505_ = !lean_is_exclusive(v_x_1461_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1493_ = v_x_1461_;
v_isShared_1494_ = v_isSharedCheck_1505_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_a_1491_);
lean_inc(v_a_1490_);
lean_dec(v_x_1461_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1505_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1495_; 
lean_inc_ref(v_f_1460_);
lean_inc(v___y_1465_);
lean_inc_ref(v___y_1464_);
lean_inc(v___y_1463_);
lean_inc_ref(v___y_1462_);
v___x_1495_ = lean_apply_6(v_f_1460_, v_a_1490_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, lean_box(0));
if (lean_ptr_tag(v___x_1495_) == 0)
{
lean_object* v_a_1496_; lean_object* v___y_1497_; uint8_t v___y_1498_; 
v_a_1496_ = lean_ctor_get(v___x_1495_, 0);
lean_inc(v_a_1496_);
lean_dec_ref_known(v___x_1495_, 1);
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1460_, v_a_1491_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
if (v___y_1498_ == 0)
{
lean_object* v___x_1500_; 
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 1, v___y_1497_);
lean_ctor_set(v___x_1493_, 0, v_a_1496_);
v___x_1500_ = v___x_1493_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_a_1496_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v___y_1497_);
v___x_1500_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
uint8_t v_tag_1501_; 
v_tag_1501_ = 0;
struct lean_results_1 _res = {v___x_1500_, v_tag_1501_};
return _res;
}
}
else
{
lean_dec(v_a_1496_);
lean_del_object(v___x_1493_);
struct lean_results_1 _res = {v___y_1497_, v___y_1498_};
return _res;
}
}
else
{
lean_object* v_a_1503_; uint8_t v_tag_1504_; 
lean_del_object(v___x_1493_);
lean_dec_ref(v_a_1491_);
lean_dec_ref(v_f_1460_);
v_a_1503_ = lean_ctor_get(v___x_1495_, 0);
lean_inc(v_a_1503_);
lean_dec_ref_known(v___x_1495_, 1);
v_tag_1504_ = 1;
struct lean_results_1 _res = {v_a_1503_, v_tag_1504_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(lean_object* v_f_1506_, size_t v_sz_1507_, size_t v_i_1508_, lean_object* v_bs_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
uint8_t v___x_1515_; 
v___x_1515_ = lean_usize_dec_lt(v_i_1508_, v_sz_1507_);
if (v___x_1515_ == 0)
{
uint8_t v_tag_1516_; 
lean_dec_ref(v_f_1506_);
v_tag_1516_ = 0;
struct lean_results_1 _res = {v_bs_1509_, v_tag_1516_};
return _res;
}
else
{
lean_object* v_v_1517_; lean_object* v___x_1518_; lean_object* v_bs_x27_1519_; lean_object* v___y_1520_; uint8_t v___y_1521_; 
v_v_1517_ = lean_array_uget(v_bs_1509_, v_i_1508_);
v___x_1518_ = lean_unsigned_to_nat(0u);
v_bs_x27_1519_ = lean_array_uset(v_bs_1509_, v_i_1508_, v___x_1518_);
lean_inc_ref(v_f_1506_);
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1506_, v_v_1517_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_);
v___y_1520_ = _res.v0;
v___y_1521_ = _res.v1;
}
if (v___y_1521_ == 0)
{
size_t v___x_1522_; size_t v___x_1523_; lean_object* v___x_1524_; 
v___x_1522_ = ((size_t)1ULL);
v___x_1523_ = lean_usize_add(v_i_1508_, v___x_1522_);
v___x_1524_ = lean_array_uset(v_bs_x27_1519_, v_i_1508_, v___y_1520_);
v_i_1508_ = v___x_1523_;
v_bs_1509_ = v___x_1524_;
goto _start;
}
else
{
uint8_t v_tag_1527_; 
lean_dec_ref(v_bs_x27_1519_);
lean_dec_ref(v_f_1506_);
v_tag_1527_ = 1;
struct lean_results_1 _res = {v___y_1520_, v_tag_1527_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_1528_, lean_object* v_sz_1529_, lean_object* v_i_1530_, lean_object* v_bs_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
size_t v_sz_boxed_1537_; size_t v_i_boxed_1538_; lean_object* v_res_1539_; 
v_sz_boxed_1537_ = lean_unbox_usize(v_sz_1529_);
lean_dec(v_sz_1529_);
v_i_boxed_1538_ = lean_unbox_usize(v_i_1530_);
lean_dec(v_i_1530_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(v_f_1528_, v_sz_boxed_1537_, v_i_boxed_1538_, v_bs_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
v_res_1539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1539_, 0, _res.v0);
}
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg___boxed(lean_object* v_f_1540_, lean_object* v_x_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v_res_1547_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1540_, v_x_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
v_res_1547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1547_, 0, _res.v0);
}
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(lean_object* v_t_1548_, lean_object* v_k_1549_){
_start:
{
if (!lean_is_scalar(v_t_1548_))
{
lean_object* v_k_1550_; lean_object* v_v_1551_; lean_object* v_l_1552_; lean_object* v_r_1553_; uint8_t v___x_1554_; 
v_k_1550_ = lean_ctor_get(v_t_1548_, 1);
v_v_1551_ = lean_ctor_get(v_t_1548_, 2);
v_l_1552_ = lean_ctor_get(v_t_1548_, 3);
v_r_1553_ = lean_ctor_get(v_t_1548_, 4);
v___x_1554_ = lean_nat_dec_lt(v_k_1549_, v_k_1550_);
if (v___x_1554_ == 0)
{
uint8_t v___x_1555_; 
v___x_1555_ = lean_nat_dec_eq(v_k_1549_, v_k_1550_);
if (v___x_1555_ == 0)
{
v_t_1548_ = v_r_1553_;
goto _start;
}
else
{
lean_object* v___x_1557_; 
lean_inc(v_v_1551_);
v___x_1557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1557_, 0, v_v_1551_);
return v___x_1557_;
}
}
else
{
v_t_1548_ = v_l_1552_;
goto _start;
}
}
else
{
lean_object* v___x_1559_; 
v___x_1559_ = lean_box(0);
return v___x_1559_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg___boxed(lean_object* v_t_1560_, lean_object* v_k_1561_){
_start:
{
lean_object* v_res_1562_; 
v_res_1562_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(v_t_1560_, v_k_1561_);
lean_dec(v_k_1561_);
lean_dec(v_t_1560_);
return v_res_1562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0(lean_object* v_pm_1563_, lean_object* v_merger_1564_, lean_object* v_info_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_subexprPos_1571_; lean_object* v___x_1572_; 
v_subexprPos_1571_ = lean_ctor_get(v_info_1565_, 1);
v___x_1572_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(v_pm_1563_, v_subexprPos_1571_);
if (!lean_is_scalar(v___x_1572_))
{
lean_object* v_val_1574_; lean_object* v___x_1575_; 
v_val_1574_ = lean_ctor_get(v___x_1572_, 0);
lean_inc(v_val_1574_);
lean_dec_ref_known(v___x_1572_, 1);
lean_inc(v___y_1569_);
lean_inc_ref(v___y_1568_);
lean_inc(v___y_1567_);
lean_inc_ref(v___y_1566_);
v___x_1575_ = lean_apply_7(v_merger_1564_, v_info_1565_, v_val_1574_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1575_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1575_);
lean_dec_ref(v___x_1575_);
return _res;
}
else
{
uint8_t v_tag_1573_; 
lean_dec_ref(v_merger_1564_);
v_tag_1573_ = 0;
struct lean_results_1 _res = {v_info_1565_, v_tag_1573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0___boxed(lean_object* v_pm_1576_, lean_object* v_merger_1577_, lean_object* v_info_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_){
_start:
{
lean_object* v_res_1584_; 
{
struct lean_results_1 _res = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0(v_pm_1576_, v_merger_1577_, v_info_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v_res_1584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1584_, 0, _res.v0);
}
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec(v_pm_1576_);
return v_res_1584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(lean_object* v_merger_1585_, lean_object* v_pm_1586_, lean_object* v_tt_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
if (!lean_is_scalar(v_pm_1586_))
{
lean_object* v___f_1593_; 
v___f_1593_ = lean_alloc_closure((void*)(l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1593_, 0, v_pm_1586_);
lean_closure_set(v___f_1593_, 1, v_merger_1585_);
return l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v___f_1593_, v_tt_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
}
else
{
uint8_t v_tag_1596_; 
lean_dec_ref(v_merger_1585_);
v_tag_1596_ = 0;
struct lean_results_1 _res = {v_tt_1587_, v_tag_1596_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___boxed(lean_object* v_merger_1597_, lean_object* v_pm_1598_, lean_object* v_tt_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
lean_object* v_res_1605_; 
{
struct lean_results_1 _res = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v_merger_1597_, v_pm_1598_, v_tt_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_);
v_res_1605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1605_, 0, _res.v0);
}
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
return v_res_1605_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(uint8_t v_useAfter_1606_, lean_object* v_diff_1607_, lean_object* v_info_u2081_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
lean_object* v___x_1614_; lean_object* v___f_1615_; 
v___x_1614_ = lean_box(v_useAfter_1606_);
v___f_1615_ = lean_alloc_closure((void*)(l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1615_, 0, v___x_1614_);
if (v_useAfter_1606_ == 0)
{
lean_object* v_changesBefore_1616_; 
v_changesBefore_1616_ = lean_ctor_get(v_diff_1607_, 0);
lean_inc(v_changesBefore_1616_);
lean_dec_ref(v_diff_1607_);
return l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v___f_1615_, v_changesBefore_1616_, v_info_u2081_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_);
}
else
{
lean_object* v_changesAfter_1619_; 
v_changesAfter_1619_ = lean_ctor_get(v_diff_1607_, 1);
lean_inc(v_changesAfter_1619_);
lean_dec_ref(v_diff_1607_);
return l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v___f_1615_, v_changesAfter_1619_, v_info_u2081_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___boxed(lean_object* v_useAfter_1622_, lean_object* v_diff_1623_, lean_object* v_info_u2081_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
uint8_t v_useAfter_boxed_1630_; lean_object* v_res_1631_; 
v_useAfter_boxed_1630_ = lean_unbox(v_useAfter_1622_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(v_useAfter_boxed_1630_, v_diff_1623_, v_info_u2081_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
v_res_1631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1631_, 0, _res.v0);
}
lean_dec(v_a_1628_);
lean_dec_ref(v_a_1627_);
lean_dec(v_a_1626_);
lean_dec_ref(v_a_1625_);
return v_res_1631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0(lean_object* v_00_u03b1_1632_, lean_object* v_merger_1633_, lean_object* v_pm_1634_, lean_object* v_tt_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
return l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v_merger_1633_, v_pm_1634_, v_tt_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___boxed(lean_object* v_00_u03b1_1643_, lean_object* v_merger_1644_, lean_object* v_pm_1645_, lean_object* v_tt_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
lean_object* v_res_1652_; 
{
struct lean_results_1 _res = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0(v_00_u03b1_1643_, v_merger_1644_, v_pm_1645_, v_tt_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_);
v_res_1652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1652_, 0, _res.v0);
}
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0(lean_object* v_00_u03b4_1653_, lean_object* v_t_1654_, lean_object* v_k_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(v_t_1654_, v_k_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___boxed(lean_object* v_00_u03b4_1657_, lean_object* v_t_1658_, lean_object* v_k_1659_){
_start:
{
lean_object* v_res_1660_; 
v_res_1660_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0(v_00_u03b4_1657_, v_t_1658_, v_k_1659_);
lean_dec(v_k_1659_);
lean_dec(v_t_1658_);
return v_res_1660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1(lean_object* v_00_u03b1_1661_, lean_object* v_00_u03b2_1662_, lean_object* v_f_1663_, lean_object* v_x_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_){
_start:
{
return l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1663_, v_x_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1672_, lean_object* v_00_u03b2_1673_, lean_object* v_f_1674_, lean_object* v_x_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_){
_start:
{
lean_object* v_res_1681_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1(v_00_u03b1_1672_, v_00_u03b2_1673_, v_f_1674_, v_x_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_);
v_res_1681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1681_, 0, _res.v0);
}
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
return v_res_1681_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1682_, lean_object* v_00_u03b2_1683_, lean_object* v_f_1684_, size_t v_sz_1685_, size_t v_i_1686_, lean_object* v_bs_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(v_f_1684_, v_sz_1685_, v_i_1686_, v_bs_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1695_, lean_object* v_00_u03b2_1696_, lean_object* v_f_1697_, lean_object* v_sz_1698_, lean_object* v_i_1699_, lean_object* v_bs_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
size_t v_sz_boxed_1706_; size_t v_i_boxed_1707_; lean_object* v_res_1708_; 
v_sz_boxed_1706_ = lean_unbox_usize(v_sz_1698_);
lean_dec(v_sz_1698_);
v_i_boxed_1707_ = lean_unbox_usize(v_i_1699_);
lean_dec(v_i_1699_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2(v_00_u03b1_1695_, v_00_u03b2_1696_, v_f_1697_, v_sz_boxed_1706_, v_i_boxed_1707_, v_bs_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
return v_res_1708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(lean_object* v_e_1709_, lean_object* v___y_1710_){
_start:
{
uint8_t v___x_1712_; 
v___x_1712_ = l_Lean_Expr_hasMVar(v_e_1709_);
if (v___x_1712_ == 0)
{
uint8_t v_tag_1713_; 
v_tag_1713_ = 0;
struct lean_results_1 _res = {v_e_1709_, v_tag_1713_};
return _res;
}
else
{
lean_object* v___x_1714_; lean_object* v_mctx_1715_; lean_object* v___x_1716_; lean_object* v_fst_1717_; lean_object* v_snd_1718_; lean_object* v___x_1719_; lean_object* v_cache_1720_; lean_object* v_zetaDeltaFVarIds_1721_; lean_object* v_postponed_1722_; lean_object* v_diag_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1732_; 
v___x_1714_ = lean_st_ref_get(v___y_1710_);
v_mctx_1715_ = lean_ctor_get(v___x_1714_, 0);
lean_inc_ref(v_mctx_1715_);
lean_dec(v___x_1714_);
v___x_1716_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1709_, v_mctx_1715_);
v_fst_1717_ = lean_ctor_get(v___x_1716_, 0);
lean_inc(v_fst_1717_);
v_snd_1718_ = lean_ctor_get(v___x_1716_, 1);
lean_inc(v_snd_1718_);
lean_dec_ref(v___x_1716_);
v___x_1719_ = lean_st_ref_take(v___y_1710_);
v_cache_1720_ = lean_ctor_get(v___x_1719_, 1);
v_zetaDeltaFVarIds_1721_ = lean_ctor_get(v___x_1719_, 2);
v_postponed_1722_ = lean_ctor_get(v___x_1719_, 3);
v_diag_1723_ = lean_ctor_get(v___x_1719_, 4);
v_isSharedCheck_1732_ = !lean_is_exclusive(v___x_1719_);
if (v_isSharedCheck_1732_ == 0)
{
lean_object* v_unused_1733_; 
v_unused_1733_ = lean_ctor_get(v___x_1719_, 0);
lean_dec(v_unused_1733_);
v___x_1725_ = v___x_1719_;
v_isShared_1726_ = v_isSharedCheck_1732_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_diag_1723_);
lean_inc(v_postponed_1722_);
lean_inc(v_zetaDeltaFVarIds_1721_);
lean_inc(v_cache_1720_);
lean_dec(v___x_1719_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1732_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v___x_1728_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 0, v_snd_1718_);
v___x_1728_ = v___x_1725_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_snd_1718_);
lean_ctor_set(v_reuseFailAlloc_1731_, 1, v_cache_1720_);
lean_ctor_set(v_reuseFailAlloc_1731_, 2, v_zetaDeltaFVarIds_1721_);
lean_ctor_set(v_reuseFailAlloc_1731_, 3, v_postponed_1722_);
lean_ctor_set(v_reuseFailAlloc_1731_, 4, v_diag_1723_);
v___x_1728_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
lean_object* v___x_1729_; uint8_t v_tag_1730_; 
v___x_1729_ = lean_st_ref_put(v___y_1710_, v___x_1728_);
v_tag_1730_ = 0;
struct lean_results_1 _res = {v_fst_1717_, v_tag_1730_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg___boxed(lean_object* v_e_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v_res_1737_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_e_1734_, v___y_1735_);
v_res_1737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1737_, 0, _res.v0);
}
lean_dec(v___y_1735_);
return v_res_1737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0(lean_object* v_e_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_e_1738_, v___y_1740_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___boxed(lean_object* v_e_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v_res_1752_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0(v_e_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v_res_1752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1752_, 0, _res.v0);
}
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
return v_res_1752_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1(void){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0));
v___x_1755_ = l_Lean_stringToMessageData(v___x_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(uint8_t v_useAfter_1756_, lean_object* v_t_u2080_1757_, lean_object* v_h_u2081_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_names_1764_; lean_object* v_fvarIds_1765_; lean_object* v_type_1766_; lean_object* v_val_x3f_1767_; lean_object* v_isInstance_x3f_1768_; lean_object* v_isType_x3f_1769_; lean_object* v_isInserted_x3f_1770_; lean_object* v_isRemoved_x3f_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1799_; 
v_names_1764_ = lean_ctor_get(v_h_u2081_1758_, 0);
v_fvarIds_1765_ = lean_ctor_get(v_h_u2081_1758_, 1);
v_type_1766_ = lean_ctor_get(v_h_u2081_1758_, 2);
v_val_x3f_1767_ = lean_ctor_get(v_h_u2081_1758_, 3);
v_isInstance_x3f_1768_ = lean_ctor_get(v_h_u2081_1758_, 4);
v_isType_x3f_1769_ = lean_ctor_get(v_h_u2081_1758_, 5);
v_isInserted_x3f_1770_ = lean_ctor_get(v_h_u2081_1758_, 6);
v_isRemoved_x3f_1771_ = lean_ctor_get(v_h_u2081_1758_, 7);
v_isSharedCheck_1799_ = !lean_is_exclusive(v_h_u2081_1758_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1773_ = v_h_u2081_1758_;
v_isShared_1774_ = v_isSharedCheck_1799_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_isRemoved_x3f_1771_);
lean_inc(v_isInserted_x3f_1770_);
lean_inc(v_isType_x3f_1769_);
lean_inc(v_isInstance_x3f_1768_);
lean_inc(v_val_x3f_1767_);
lean_inc(v_type_1766_);
lean_inc(v_fvarIds_1765_);
lean_inc(v_names_1764_);
lean_dec(v_h_u2081_1758_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1799_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; uint8_t v___x_1777_; 
v___x_1775_ = lean_unsigned_to_nat(0u);
v___x_1776_ = lean_array_get_size(v_fvarIds_1765_);
v___x_1777_ = lean_nat_dec_lt(v___x_1775_, v___x_1776_);
if (v___x_1777_ == 0)
{
lean_object* v___x_1778_; 
lean_del_object(v___x_1773_);
lean_dec(v_isRemoved_x3f_1771_);
lean_dec(v_isInserted_x3f_1770_);
lean_dec(v_isType_x3f_1769_);
lean_dec(v_isInstance_x3f_1768_);
lean_dec(v_val_x3f_1767_);
lean_dec_ref(v_type_1766_);
lean_dec_ref(v_fvarIds_1765_);
lean_dec_ref(v_names_1764_);
lean_dec_ref(v_t_u2080_1757_);
v___x_1778_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1);
return l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_1778_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1781_ = lean_array_fget_borrowed(v_fvarIds_1765_, v___x_1775_);
lean_inc(v___x_1781_);
v___x_1782_ = l_Lean_Expr_fvar___override(v___x_1781_);
v___x_1783_ = lean_infer_type(v___x_1782_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
if (lean_ptr_tag(v___x_1783_) == 0)
{
lean_object* v_a_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; lean_object* v___y_1787_; uint8_t v___y_1788_; 
v_a_1784_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_a_1784_);
lean_dec_ref_known(v___x_1783_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_a_1784_, v_a_1760_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(v_t_u2080_1757_, v___y_1785_, v_useAfter_1756_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
lean_object* v___y_1789_; uint8_t v___y_1790_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(v_useAfter_1756_, v___y_1787_, v_type_1766_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
lean_object* v___x_1792_; 
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 2, v___y_1789_);
v___x_1792_ = v___x_1773_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v_names_1764_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v_fvarIds_1765_);
lean_ctor_set(v_reuseFailAlloc_1794_, 2, v___y_1789_);
lean_ctor_set(v_reuseFailAlloc_1794_, 3, v_val_x3f_1767_);
lean_ctor_set(v_reuseFailAlloc_1794_, 4, v_isInstance_x3f_1768_);
lean_ctor_set(v_reuseFailAlloc_1794_, 5, v_isType_x3f_1769_);
lean_ctor_set(v_reuseFailAlloc_1794_, 6, v_isInserted_x3f_1770_);
lean_ctor_set(v_reuseFailAlloc_1794_, 7, v_isRemoved_x3f_1771_);
v___x_1792_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
uint8_t v_tag_1793_; 
v_tag_1793_ = 0;
struct lean_results_1 _res = {v___x_1792_, v_tag_1793_};
return _res;
}
}
else
{
uint8_t v_tag_1795_; 
lean_del_object(v___x_1773_);
lean_dec(v_isRemoved_x3f_1771_);
lean_dec(v_isInserted_x3f_1770_);
lean_dec(v_isType_x3f_1769_);
lean_dec(v_isInstance_x3f_1768_);
lean_dec(v_val_x3f_1767_);
lean_dec_ref(v_fvarIds_1765_);
lean_dec_ref(v_names_1764_);
v_tag_1795_ = 1;
struct lean_results_1 _res = {v___y_1789_, v_tag_1795_};
return _res;
}
}
else
{
uint8_t v_tag_1796_; 
lean_del_object(v___x_1773_);
lean_dec(v_isRemoved_x3f_1771_);
lean_dec(v_isInserted_x3f_1770_);
lean_dec(v_isType_x3f_1769_);
lean_dec(v_isInstance_x3f_1768_);
lean_dec(v_val_x3f_1767_);
lean_dec_ref(v_type_1766_);
lean_dec_ref(v_fvarIds_1765_);
lean_dec_ref(v_names_1764_);
v_tag_1796_ = 1;
struct lean_results_1 _res = {v___y_1787_, v_tag_1796_};
return _res;
}
}
else
{
lean_object* v_a_1797_; uint8_t v_tag_1798_; 
lean_del_object(v___x_1773_);
lean_dec(v_isRemoved_x3f_1771_);
lean_dec(v_isInserted_x3f_1770_);
lean_dec(v_isType_x3f_1769_);
lean_dec(v_isInstance_x3f_1768_);
lean_dec(v_val_x3f_1767_);
lean_dec_ref(v_type_1766_);
lean_dec_ref(v_fvarIds_1765_);
lean_dec_ref(v_names_1764_);
lean_dec_ref(v_t_u2080_1757_);
v_a_1797_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_a_1797_);
lean_dec_ref_known(v___x_1783_, 1);
v_tag_1798_ = 1;
struct lean_results_1 _res = {v_a_1797_, v_tag_1798_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___boxed(lean_object* v_useAfter_1800_, lean_object* v_t_u2080_1801_, lean_object* v_h_u2081_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
uint8_t v_useAfter_boxed_1808_; lean_object* v_res_1809_; 
v_useAfter_boxed_1808_ = lean_unbox(v_useAfter_1800_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(v_useAfter_boxed_1808_, v_t_u2080_1801_, v_h_u2081_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v_res_1809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1809_, 0, _res.v0);
}
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_a_1804_);
lean_dec_ref(v_a_1803_);
return v_res_1809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(lean_object* v_ctx_u2080_1813_, uint8_t v_useAfter_1814_, lean_object* v_h_u2081_1815_, lean_object* v___x_1816_, lean_object* v___x_1817_, lean_object* v_as_1818_, size_t v_sz_1819_, size_t v_i_1820_, lean_object* v_b_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
uint8_t v___x_1827_; 
v___x_1827_ = lean_usize_dec_lt(v_i_1820_, v_sz_1819_);
if (v___x_1827_ == 0)
{
uint8_t v_tag_1828_; 
lean_dec_ref(v___x_1817_);
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_h_u2081_1815_);
v_tag_1828_ = 0;
struct lean_results_1 _res = {v_b_1821_, v_tag_1828_};
return _res;
}
else
{
lean_object* v_a_1829_; lean_object* v_fst_1830_; lean_object* v_snd_1831_; lean_object* v___x_1833_; uint8_t v_isShared_1834_; uint8_t v_isSharedCheck_1908_; 
lean_dec_ref(v_b_1821_);
v_a_1829_ = lean_array_uget(v_as_1818_, v_i_1820_);
v_fst_1830_ = lean_ctor_get(v_a_1829_, 0);
v_snd_1831_ = lean_ctor_get(v_a_1829_, 1);
v_isSharedCheck_1908_ = !lean_is_exclusive(v_a_1829_);
if (v_isSharedCheck_1908_ == 0)
{
v___x_1833_ = v_a_1829_;
v_isShared_1834_ = v_isSharedCheck_1908_;
goto v_resetjp_1832_;
}
else
{
lean_inc(v_snd_1831_);
lean_inc(v_fst_1830_);
lean_dec(v_a_1829_);
v___x_1833_ = lean_box(0);
v_isShared_1834_ = v_isSharedCheck_1908_;
goto v_resetjp_1832_;
}
v_resetjp_1832_:
{
lean_object* v___x_1835_; uint8_t v___x_1836_; 
v___x_1835_ = lean_box(0);
v___x_1836_ = l_Lean_LocalContext_contains(v_ctx_u2080_1813_, v_snd_1831_);
lean_dec(v_snd_1831_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1837_ = lean_box(0);
v___x_1838_ = l_Lean_Name_str___override(v___x_1837_, v_fst_1830_);
v___x_1839_ = l_Lean_LocalContext_findFromUserName_x3f(v_ctx_u2080_1813_, v___x_1838_);
lean_dec(v___x_1838_);
if (lean_obj_tag(v___x_1839_) == 1)
{
lean_object* v_val_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1858_; 
lean_dec_ref(v___x_1817_);
lean_dec_ref(v___x_1816_);
v_val_1840_ = lean_ctor_get(v___x_1839_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1839_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1842_ = v___x_1839_;
v_isShared_1843_ = v_isSharedCheck_1858_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_val_1840_);
lean_dec(v___x_1839_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1858_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v___x_1844_; lean_object* v___y_1845_; uint8_t v___y_1846_; 
v___x_1844_ = l_Lean_LocalDecl_type(v_val_1840_);
lean_dec(v_val_1840_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v___x_1844_, v___y_1823_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
lean_object* v___y_1847_; uint8_t v___y_1848_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(v_useAfter_1814_, v___y_1845_, v_h_u2081_1815_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
if (v___y_1848_ == 0)
{
lean_object* v___x_1850_; 
if (v_isShared_1843_ == 0)
{
lean_ctor_set(v___x_1842_, 0, v___y_1847_);
v___x_1850_ = v___x_1842_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v___y_1847_);
v___x_1850_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
lean_object* v___x_1852_; 
if (v_isShared_1834_ == 0)
{
lean_ctor_set(v___x_1833_, 1, v___x_1835_);
lean_ctor_set(v___x_1833_, 0, v___x_1850_);
v___x_1852_ = v___x_1833_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v___x_1850_);
lean_ctor_set(v_reuseFailAlloc_1854_, 1, v___x_1835_);
v___x_1852_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
uint8_t v_tag_1853_; 
v_tag_1853_ = 0;
struct lean_results_1 _res = {v___x_1852_, v_tag_1853_};
return _res;
}
}
}
else
{
uint8_t v_tag_1856_; 
lean_del_object(v___x_1842_);
lean_del_object(v___x_1833_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1847_, v_tag_1856_};
return _res;
}
}
else
{
uint8_t v_tag_1857_; 
lean_del_object(v___x_1842_);
lean_del_object(v___x_1833_);
lean_dec_ref(v_h_u2081_1815_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1857_};
return _res;
}
}
}
else
{
lean_dec(v___x_1839_);
if (v_useAfter_1814_ == 0)
{
lean_object* v_type_1859_; lean_object* v_val_x3f_1860_; lean_object* v_isInstance_x3f_1861_; lean_object* v_isType_x3f_1862_; lean_object* v_isInserted_x3f_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1877_; 
v_type_1859_ = lean_ctor_get(v_h_u2081_1815_, 2);
v_val_x3f_1860_ = lean_ctor_get(v_h_u2081_1815_, 3);
v_isInstance_x3f_1861_ = lean_ctor_get(v_h_u2081_1815_, 4);
v_isType_x3f_1862_ = lean_ctor_get(v_h_u2081_1815_, 5);
v_isInserted_x3f_1863_ = lean_ctor_get(v_h_u2081_1815_, 6);
v_isSharedCheck_1877_ = !lean_is_exclusive(v_h_u2081_1815_);
if (v_isSharedCheck_1877_ == 0)
{
lean_object* v_unused_1878_; lean_object* v_unused_1879_; lean_object* v_unused_1880_; 
v_unused_1878_ = lean_ctor_get(v_h_u2081_1815_, 7);
lean_dec(v_unused_1878_);
v_unused_1879_ = lean_ctor_get(v_h_u2081_1815_, 1);
lean_dec(v_unused_1879_);
v_unused_1880_ = lean_ctor_get(v_h_u2081_1815_, 0);
lean_dec(v_unused_1880_);
v___x_1865_ = v_h_u2081_1815_;
v_isShared_1866_ = v_isSharedCheck_1877_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_isInserted_x3f_1863_);
lean_inc(v_isType_x3f_1862_);
lean_inc(v_isInstance_x3f_1861_);
lean_inc(v_val_x3f_1860_);
lean_inc(v_type_1859_);
lean_dec(v_h_u2081_1815_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1877_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1870_; 
v___x_1867_ = lean_box(v___x_1827_);
v___x_1868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1867_);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 7, v___x_1868_);
lean_ctor_set(v___x_1865_, 1, v___x_1817_);
lean_ctor_set(v___x_1865_, 0, v___x_1816_);
v___x_1870_ = v___x_1865_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v___x_1816_);
lean_ctor_set(v_reuseFailAlloc_1876_, 1, v___x_1817_);
lean_ctor_set(v_reuseFailAlloc_1876_, 2, v_type_1859_);
lean_ctor_set(v_reuseFailAlloc_1876_, 3, v_val_x3f_1860_);
lean_ctor_set(v_reuseFailAlloc_1876_, 4, v_isInstance_x3f_1861_);
lean_ctor_set(v_reuseFailAlloc_1876_, 5, v_isType_x3f_1862_);
lean_ctor_set(v_reuseFailAlloc_1876_, 6, v_isInserted_x3f_1863_);
lean_ctor_set(v_reuseFailAlloc_1876_, 7, v___x_1868_);
v___x_1870_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
if (v_isShared_1834_ == 0)
{
lean_ctor_set(v___x_1833_, 1, v___x_1835_);
lean_ctor_set(v___x_1833_, 0, v___x_1871_);
v___x_1873_ = v___x_1833_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v___x_1835_);
v___x_1873_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
uint8_t v_tag_1874_; 
v_tag_1874_ = 0;
struct lean_results_1 _res = {v___x_1873_, v_tag_1874_};
return _res;
}
}
}
}
else
{
lean_object* v_type_1881_; lean_object* v_val_x3f_1882_; lean_object* v_isInstance_x3f_1883_; lean_object* v_isType_x3f_1884_; lean_object* v_isRemoved_x3f_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1899_; 
v_type_1881_ = lean_ctor_get(v_h_u2081_1815_, 2);
v_val_x3f_1882_ = lean_ctor_get(v_h_u2081_1815_, 3);
v_isInstance_x3f_1883_ = lean_ctor_get(v_h_u2081_1815_, 4);
v_isType_x3f_1884_ = lean_ctor_get(v_h_u2081_1815_, 5);
v_isRemoved_x3f_1885_ = lean_ctor_get(v_h_u2081_1815_, 7);
v_isSharedCheck_1899_ = !lean_is_exclusive(v_h_u2081_1815_);
if (v_isSharedCheck_1899_ == 0)
{
lean_object* v_unused_1900_; lean_object* v_unused_1901_; lean_object* v_unused_1902_; 
v_unused_1900_ = lean_ctor_get(v_h_u2081_1815_, 6);
lean_dec(v_unused_1900_);
v_unused_1901_ = lean_ctor_get(v_h_u2081_1815_, 1);
lean_dec(v_unused_1901_);
v_unused_1902_ = lean_ctor_get(v_h_u2081_1815_, 0);
lean_dec(v_unused_1902_);
v___x_1887_ = v_h_u2081_1815_;
v_isShared_1888_ = v_isSharedCheck_1899_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_isRemoved_x3f_1885_);
lean_inc(v_isType_x3f_1884_);
lean_inc(v_isInstance_x3f_1883_);
lean_inc(v_val_x3f_1882_);
lean_inc(v_type_1881_);
lean_dec(v_h_u2081_1815_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1899_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1892_; 
v___x_1889_ = lean_box(v___x_1827_);
v___x_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
if (v_isShared_1888_ == 0)
{
lean_ctor_set(v___x_1887_, 6, v___x_1890_);
lean_ctor_set(v___x_1887_, 1, v___x_1817_);
lean_ctor_set(v___x_1887_, 0, v___x_1816_);
v___x_1892_ = v___x_1887_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v___x_1816_);
lean_ctor_set(v_reuseFailAlloc_1898_, 1, v___x_1817_);
lean_ctor_set(v_reuseFailAlloc_1898_, 2, v_type_1881_);
lean_ctor_set(v_reuseFailAlloc_1898_, 3, v_val_x3f_1882_);
lean_ctor_set(v_reuseFailAlloc_1898_, 4, v_isInstance_x3f_1883_);
lean_ctor_set(v_reuseFailAlloc_1898_, 5, v_isType_x3f_1884_);
lean_ctor_set(v_reuseFailAlloc_1898_, 6, v___x_1890_);
lean_ctor_set(v_reuseFailAlloc_1898_, 7, v_isRemoved_x3f_1885_);
v___x_1892_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
lean_object* v___x_1893_; lean_object* v___x_1895_; 
v___x_1893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
if (v_isShared_1834_ == 0)
{
lean_ctor_set(v___x_1833_, 1, v___x_1835_);
lean_ctor_set(v___x_1833_, 0, v___x_1893_);
v___x_1895_ = v___x_1833_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v___x_1893_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v___x_1835_);
v___x_1895_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
uint8_t v_tag_1896_; 
v_tag_1896_ = 0;
struct lean_results_1 _res = {v___x_1895_, v_tag_1896_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1903_; size_t v___x_1904_; size_t v___x_1905_; 
lean_del_object(v___x_1833_);
lean_dec(v_fst_1830_);
v___x_1903_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0));
v___x_1904_ = ((size_t)1ULL);
v___x_1905_ = lean_usize_add(v_i_1820_, v___x_1904_);
v_i_1820_ = v___x_1905_;
v_b_1821_ = v___x_1903_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___boxed(lean_object* v_ctx_u2080_1909_, lean_object* v_useAfter_1910_, lean_object* v_h_u2081_1911_, lean_object* v___x_1912_, lean_object* v___x_1913_, lean_object* v_as_1914_, lean_object* v_sz_1915_, lean_object* v_i_1916_, lean_object* v_b_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
uint8_t v_useAfter_boxed_1923_; size_t v_sz_boxed_1924_; size_t v_i_boxed_1925_; lean_object* v_res_1926_; 
v_useAfter_boxed_1923_ = lean_unbox(v_useAfter_1910_);
v_sz_boxed_1924_ = lean_unbox_usize(v_sz_1915_);
lean_dec(v_sz_1915_);
v_i_boxed_1925_ = lean_unbox_usize(v_i_1916_);
lean_dec(v_i_1916_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(v_ctx_u2080_1909_, v_useAfter_boxed_1923_, v_h_u2081_1911_, v___x_1912_, v___x_1913_, v_as_1914_, v_sz_boxed_1924_, v_i_boxed_1925_, v_b_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
v_res_1926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1926_, 0, _res.v0);
}
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec_ref(v_as_1914_);
lean_dec_ref(v_ctx_u2080_1909_);
return v_res_1926_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(uint8_t v_useAfter_1927_, lean_object* v_ctx_u2080_1928_, lean_object* v_h_u2081_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_){
_start:
{
lean_object* v_names_1935_; lean_object* v_fvarIds_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; size_t v_sz_1939_; size_t v___x_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; 
v_names_1935_ = lean_ctor_get(v_h_u2081_1929_, 0);
v_fvarIds_1936_ = lean_ctor_get(v_h_u2081_1929_, 1);
v___x_1937_ = l_Array_zip___redArg(v_names_1935_, v_fvarIds_1936_);
v___x_1938_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0));
v_sz_1939_ = lean_array_size(v___x_1937_);
v___x_1940_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_1936_);
lean_inc_ref(v_names_1935_);
lean_inc_ref(v_h_u2081_1929_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(v_ctx_u2080_1928_, v_useAfter_1927_, v_h_u2081_1929_, v_names_1935_, v_fvarIds_1936_, v___x_1937_, v_sz_1939_, v___x_1940_, v___x_1938_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_);
v___y_1941_ = _res.v0;
v___y_1942_ = _res.v1;
}
lean_dec_ref(v___x_1937_);
if (v___y_1942_ == 0)
{
lean_object* v_fst_1943_; 
v_fst_1943_ = lean_ctor_get(v___y_1941_, 0);
lean_inc(v_fst_1943_);
lean_dec(v___y_1941_);
if (!lean_is_scalar(v_fst_1943_))
{
lean_object* v_val_1945_; uint8_t v_tag_1946_; 
lean_dec_ref(v_h_u2081_1929_);
v_val_1945_ = lean_ctor_get(v_fst_1943_, 0);
lean_inc(v_val_1945_);
lean_dec_ref_known(v_fst_1943_, 1);
v_tag_1946_ = 0;
struct lean_results_1 _res = {v_val_1945_, v_tag_1946_};
return _res;
}
else
{
uint8_t v_tag_1944_; 
v_tag_1944_ = 0;
struct lean_results_1 _res = {v_h_u2081_1929_, v_tag_1944_};
return _res;
}
}
else
{
uint8_t v_tag_1947_; 
lean_dec_ref(v_h_u2081_1929_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1941_, v_tag_1947_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle___boxed(lean_object* v_useAfter_1948_, lean_object* v_ctx_u2080_1949_, lean_object* v_h_u2081_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_){
_start:
{
uint8_t v_useAfter_boxed_1956_; lean_object* v_res_1957_; 
v_useAfter_boxed_1956_ = lean_unbox(v_useAfter_1948_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(v_useAfter_boxed_1956_, v_ctx_u2080_1949_, v_h_u2081_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
v_res_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1957_, 0, _res.v0);
}
lean_dec(v_a_1954_);
lean_dec_ref(v_a_1953_);
lean_dec(v_a_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_ctx_u2080_1949_);
return v_res_1957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(uint8_t v_useAfter_1958_, lean_object* v_lctx_u2080_1959_, size_t v_sz_1960_, size_t v_i_1961_, lean_object* v_bs_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_){
_start:
{
uint8_t v___x_1968_; 
v___x_1968_ = lean_usize_dec_lt(v_i_1961_, v_sz_1960_);
if (v___x_1968_ == 0)
{
uint8_t v_tag_1969_; 
v_tag_1969_ = 0;
struct lean_results_1 _res = {v_bs_1962_, v_tag_1969_};
return _res;
}
else
{
lean_object* v_v_1970_; lean_object* v___x_1971_; lean_object* v_bs_x27_1972_; lean_object* v___y_1973_; uint8_t v___y_1974_; 
v_v_1970_ = lean_array_uget(v_bs_1962_, v_i_1961_);
v___x_1971_ = lean_unsigned_to_nat(0u);
v_bs_x27_1972_ = lean_array_uset(v_bs_1962_, v_i_1961_, v___x_1971_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(v_useAfter_1958_, v_lctx_u2080_1959_, v_v_1970_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
size_t v___x_1975_; size_t v___x_1976_; lean_object* v___x_1977_; 
v___x_1975_ = ((size_t)1ULL);
v___x_1976_ = lean_usize_add(v_i_1961_, v___x_1975_);
v___x_1977_ = lean_array_uset(v_bs_x27_1972_, v_i_1961_, v___y_1973_);
v_i_1961_ = v___x_1976_;
v_bs_1962_ = v___x_1977_;
goto _start;
}
else
{
uint8_t v_tag_1980_; 
lean_dec_ref(v_bs_x27_1972_);
v_tag_1980_ = 1;
struct lean_results_1 _res = {v___y_1973_, v_tag_1980_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0___boxed(lean_object* v_useAfter_1981_, lean_object* v_lctx_u2080_1982_, lean_object* v_sz_1983_, lean_object* v_i_1984_, lean_object* v_bs_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
uint8_t v_useAfter_boxed_1991_; size_t v_sz_boxed_1992_; size_t v_i_boxed_1993_; lean_object* v_res_1994_; 
v_useAfter_boxed_1991_ = lean_unbox(v_useAfter_1981_);
v_sz_boxed_1992_ = lean_unbox_usize(v_sz_1983_);
lean_dec(v_sz_1983_);
v_i_boxed_1993_ = lean_unbox_usize(v_i_1984_);
lean_dec(v_i_1984_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(v_useAfter_boxed_1991_, v_lctx_u2080_1982_, v_sz_boxed_1992_, v_i_boxed_1993_, v_bs_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
v_res_1994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1994_, 0, _res.v0);
}
lean_dec(v___y_1989_);
lean_dec_ref(v___y_1988_);
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec_ref(v_lctx_u2080_1982_);
return v_res_1994_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(uint8_t v_useAfter_1995_, lean_object* v_lctx_u2080_1996_, lean_object* v_hs_u2081_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_){
_start:
{
size_t v_sz_2003_; size_t v___x_2004_; 
v_sz_2003_ = lean_array_size(v_hs_u2081_1997_);
v___x_2004_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(v_useAfter_1995_, v_lctx_u2080_1996_, v_sz_2003_, v___x_2004_, v_hs_u2081_1997_, v_a_1998_, v_a_1999_, v_a_2000_, v_a_2001_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses___boxed(lean_object* v_useAfter_2007_, lean_object* v_lctx_u2080_2008_, lean_object* v_hs_u2081_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
uint8_t v_useAfter_boxed_2015_; lean_object* v_res_2016_; 
v_useAfter_boxed_2015_ = lean_unbox(v_useAfter_2007_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(v_useAfter_boxed_2015_, v_lctx_u2080_2008_, v_hs_u2081_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_);
v_res_2016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2016_, 0, _res.v0);
}
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec_ref(v_lctx_u2080_2008_);
return v_res_2016_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2(void){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2021_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__1));
v___x_2022_ = l_Lean_stringToMessageData(v___x_2021_);
return v___x_2022_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4(void){
_start:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2024_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__3));
v___x_2025_ = l_Lean_stringToMessageData(v___x_2024_);
return v___x_2025_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6(void){
_start:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__5));
v___x_2028_ = l_Lean_stringToMessageData(v___x_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(uint8_t v_useAfter_2029_, lean_object* v_g_u2080_2030_, lean_object* v_i_u2081_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v___x_2037_; lean_object* v_mctx_2038_; lean_object* v___x_2039_; 
v___x_2037_ = lean_st_ref_get(v_a_2033_);
v_mctx_2038_ = lean_ctor_get(v___x_2037_, 0);
lean_inc_ref(v_mctx_2038_);
lean_dec(v___x_2037_);
v___x_2039_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2038_, v_g_u2080_2030_);
lean_dec_ref(v_mctx_2038_);
if (lean_obj_tag(v___x_2039_) == 1)
{
lean_object* v_val_2040_; lean_object* v_lctx_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v_toInteractiveGoalCore_2046_; lean_object* v_fst_2047_; lean_object* v___x_2049_; uint8_t v_isShared_2050_; uint8_t v_isSharedCheck_2112_; 
v_val_2040_ = lean_ctor_get(v___x_2039_, 0);
lean_inc(v_val_2040_);
lean_dec_ref_known(v___x_2039_, 1);
v_lctx_2041_ = lean_ctor_get(v_val_2040_, 1);
lean_inc_ref(v_lctx_2041_);
lean_dec(v_val_2040_);
v___x_2042_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2034_);
v___x_2043_ = lean_box(1);
v___x_2044_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2042_);
lean_ctor_set(v___x_2044_, 1, v___x_2043_);
lean_ctor_set(v___x_2044_, 2, v___x_2043_);
v___x_2045_ = l_Lean_LocalContext_sanitizeNames(v_lctx_2041_, v___x_2044_);
v_toInteractiveGoalCore_2046_ = lean_ctor_get(v_i_u2081_2031_, 0);
lean_inc_ref(v_toInteractiveGoalCore_2046_);
v_fst_2047_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2112_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2112_ == 0)
{
lean_object* v_unused_2113_; 
v_unused_2113_ = lean_ctor_get(v___x_2045_, 1);
lean_dec(v_unused_2113_);
v___x_2049_ = v___x_2045_;
v_isShared_2050_ = v_isSharedCheck_2112_;
goto v_resetjp_2048_;
}
else
{
lean_inc(v_fst_2047_);
lean_dec(v___x_2045_);
v___x_2049_ = lean_box(0);
v_isShared_2050_ = v_isSharedCheck_2112_;
goto v_resetjp_2048_;
}
v_resetjp_2048_:
{
lean_object* v_userName_x3f_2051_; lean_object* v_goalPrefix_2052_; lean_object* v_mvarId_2053_; lean_object* v_isRemoved_x3f_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2109_; 
v_userName_x3f_2051_ = lean_ctor_get(v_i_u2081_2031_, 1);
v_goalPrefix_2052_ = lean_ctor_get(v_i_u2081_2031_, 2);
v_mvarId_2053_ = lean_ctor_get(v_i_u2081_2031_, 3);
v_isRemoved_x3f_2054_ = lean_ctor_get(v_i_u2081_2031_, 5);
v_isSharedCheck_2109_ = !lean_is_exclusive(v_i_u2081_2031_);
if (v_isSharedCheck_2109_ == 0)
{
lean_object* v_unused_2110_; lean_object* v_unused_2111_; 
v_unused_2110_ = lean_ctor_get(v_i_u2081_2031_, 4);
lean_dec(v_unused_2110_);
v_unused_2111_ = lean_ctor_get(v_i_u2081_2031_, 0);
lean_dec(v_unused_2111_);
v___x_2056_ = v_i_u2081_2031_;
v_isShared_2057_ = v_isSharedCheck_2109_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_isRemoved_x3f_2054_);
lean_inc(v_mvarId_2053_);
lean_inc(v_goalPrefix_2052_);
lean_inc(v_userName_x3f_2051_);
lean_dec(v_i_u2081_2031_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2109_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v_hyps_2058_; lean_object* v_type_2059_; lean_object* v_ctx_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2108_; 
v_hyps_2058_ = lean_ctor_get(v_toInteractiveGoalCore_2046_, 0);
v_type_2059_ = lean_ctor_get(v_toInteractiveGoalCore_2046_, 1);
v_ctx_2060_ = lean_ctor_get(v_toInteractiveGoalCore_2046_, 2);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_toInteractiveGoalCore_2046_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2062_ = v_toInteractiveGoalCore_2046_;
v_isShared_2063_ = v_isSharedCheck_2108_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_ctx_2060_);
lean_inc(v_type_2059_);
lean_inc(v_hyps_2058_);
lean_dec(v_toInteractiveGoalCore_2046_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2108_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v___y_2064_; uint8_t v___y_2065_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(v_useAfter_2029_, v_fst_2047_, v_hyps_2058_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
lean_dec(v_fst_2047_);
if (v___y_2065_ == 0)
{
lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2066_ = l_Lean_Expr_mvar___override(v_g_u2080_2030_);
v___x_2067_ = lean_infer_type(v___x_2066_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
if (lean_ptr_tag(v___x_2067_) == 0)
{
lean_object* v_a_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2104_; 
v_a_2068_ = lean_ctor_get(v___x_2067_, 0);
v_isSharedCheck_2104_ = !lean_is_exclusive(v___x_2067_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2070_ = v___x_2067_;
v_isShared_2071_ = v_isSharedCheck_2104_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_a_2068_);
lean_dec(v___x_2067_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2104_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___y_2072_; uint8_t v___y_2073_; lean_object* v___x_2074_; lean_object* v_mctx_2075_; lean_object* v___x_2076_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_a_2068_, v_a_2033_);
v___y_2072_ = _res.v0;
v___y_2073_ = _res.v1;
}
v___x_2074_ = lean_st_ref_get(v_a_2033_);
v_mctx_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc_ref(v_mctx_2075_);
lean_dec(v___x_2074_);
v___x_2076_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2075_, v_mvarId_2053_);
lean_dec_ref(v_mctx_2075_);
if (lean_obj_tag(v___x_2076_) == 1)
{
lean_object* v_val_2077_; lean_object* v_type_2078_; lean_object* v___y_2079_; uint8_t v___y_2080_; lean_object* v___y_2081_; uint8_t v___y_2082_; 
lean_del_object(v___x_2070_);
lean_del_object(v___x_2049_);
v_val_2077_ = lean_ctor_get(v___x_2076_, 0);
lean_inc(v_val_2077_);
lean_dec_ref_known(v___x_2076_, 1);
v_type_2078_ = lean_ctor_get(v_val_2077_, 2);
lean_inc_ref(v_type_2078_);
lean_dec(v_val_2077_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_type_2078_, v_a_2033_);
v___y_2079_ = _res.v0;
v___y_2080_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(v___y_2072_, v___y_2079_, v_useAfter_2029_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
if (v___y_2082_ == 0)
{
lean_object* v___y_2083_; uint8_t v___y_2084_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(v_useAfter_2029_, v___y_2081_, v_type_2059_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2083_ = _res.v0;
v___y_2084_ = _res.v1;
}
if (v___y_2084_ == 0)
{
lean_object* v___x_2086_; 
if (v_isShared_2063_ == 0)
{
lean_ctor_set(v___x_2062_, 1, v___y_2083_);
lean_ctor_set(v___x_2062_, 0, v___y_2064_);
v___x_2086_ = v___x_2062_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v___y_2064_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v___y_2083_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_ctx_2060_);
v___x_2086_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
lean_object* v___x_2087_; lean_object* v___x_2089_; 
v___x_2087_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__0));
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 4, v___x_2087_);
lean_ctor_set(v___x_2056_, 0, v___x_2086_);
v___x_2089_ = v___x_2056_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v___x_2086_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v_userName_x3f_2051_);
lean_ctor_set(v_reuseFailAlloc_2091_, 2, v_goalPrefix_2052_);
lean_ctor_set(v_reuseFailAlloc_2091_, 3, v_mvarId_2053_);
lean_ctor_set(v_reuseFailAlloc_2091_, 4, v___x_2087_);
lean_ctor_set(v_reuseFailAlloc_2091_, 5, v_isRemoved_x3f_2054_);
v___x_2089_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
uint8_t v_tag_2090_; 
v_tag_2090_ = 0;
struct lean_results_1 _res = {v___x_2089_, v_tag_2090_};
return _res;
}
}
}
else
{
uint8_t v_tag_2093_; 
lean_dec(v___y_2064_);
lean_del_object(v___x_2062_);
lean_dec_ref(v_ctx_2060_);
lean_del_object(v___x_2056_);
lean_dec(v_isRemoved_x3f_2054_);
lean_dec(v_mvarId_2053_);
lean_dec_ref(v_goalPrefix_2052_);
lean_dec(v_userName_x3f_2051_);
v_tag_2093_ = 1;
struct lean_results_1 _res = {v___y_2083_, v_tag_2093_};
return _res;
}
}
else
{
uint8_t v_tag_2094_; 
lean_dec(v___y_2064_);
lean_del_object(v___x_2062_);
lean_dec_ref(v_ctx_2060_);
lean_dec_ref(v_type_2059_);
lean_del_object(v___x_2056_);
lean_dec(v_isRemoved_x3f_2054_);
lean_dec(v_mvarId_2053_);
lean_dec_ref(v_goalPrefix_2052_);
lean_dec(v_userName_x3f_2051_);
v_tag_2094_ = 1;
struct lean_results_1 _res = {v___y_2081_, v_tag_2094_};
return _res;
}
}
else
{
lean_object* v___x_2095_; lean_object* v___x_2097_; 
lean_dec(v___x_2076_);
lean_dec(v___y_2072_);
lean_dec(v___y_2064_);
lean_del_object(v___x_2062_);
lean_dec_ref(v_ctx_2060_);
lean_dec_ref(v_type_2059_);
lean_del_object(v___x_2056_);
lean_dec(v_isRemoved_x3f_2054_);
lean_dec_ref(v_goalPrefix_2052_);
lean_dec(v_userName_x3f_2051_);
v___x_2095_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2);
if (v_isShared_2071_ == 0)
{
lean_ctor_set_tag(v___x_2070_, 2);
lean_ctor_set(v___x_2070_, 0, v_mvarId_2053_);
v___x_2097_ = v___x_2070_;
goto v_reusejp_2096_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v_mvarId_2053_);
v___x_2097_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2096_;
}
v_reusejp_2096_:
{
lean_object* v___x_2099_; 
if (v_isShared_2050_ == 0)
{
lean_ctor_set_tag(v___x_2049_, 8);
lean_ctor_set(v___x_2049_, 1, v___x_2097_);
lean_ctor_set(v___x_2049_, 0, v___x_2095_);
v___x_2099_ = v___x_2049_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v___x_2095_);
lean_ctor_set(v_reuseFailAlloc_2102_, 1, v___x_2097_);
v___x_2099_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
return l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_2099_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
}
}
}
}
}
else
{
lean_object* v_a_2105_; uint8_t v_tag_2106_; 
lean_dec(v___y_2064_);
lean_del_object(v___x_2062_);
lean_dec_ref(v_ctx_2060_);
lean_dec_ref(v_type_2059_);
lean_del_object(v___x_2056_);
lean_dec(v_isRemoved_x3f_2054_);
lean_dec(v_mvarId_2053_);
lean_dec_ref(v_goalPrefix_2052_);
lean_dec(v_userName_x3f_2051_);
lean_del_object(v___x_2049_);
v_a_2105_ = lean_ctor_get(v___x_2067_, 0);
lean_inc(v_a_2105_);
lean_dec_ref_known(v___x_2067_, 1);
v_tag_2106_ = 1;
struct lean_results_1 _res = {v_a_2105_, v_tag_2106_};
return _res;
}
}
else
{
uint8_t v_tag_2107_; 
lean_del_object(v___x_2062_);
lean_dec_ref(v_ctx_2060_);
lean_dec_ref(v_type_2059_);
lean_del_object(v___x_2056_);
lean_dec(v_isRemoved_x3f_2054_);
lean_dec(v_mvarId_2053_);
lean_dec_ref(v_goalPrefix_2052_);
lean_dec(v_userName_x3f_2051_);
lean_del_object(v___x_2049_);
lean_dec(v_g_u2080_2030_);
v_tag_2107_ = 1;
struct lean_results_1 _res = {v___y_2064_, v_tag_2107_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_dec(v___x_2039_);
lean_dec_ref(v_i_u2081_2031_);
v___x_2114_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4);
v___x_2115_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2115_, 0, v_g_u2080_2030_);
v___x_2116_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2114_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
v___x_2117_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6);
v___x_2118_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2116_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
return l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_2118_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___boxed(lean_object* v_useAfter_2121_, lean_object* v_g_u2080_2122_, lean_object* v_i_u2081_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_){
_start:
{
uint8_t v_useAfter_boxed_2129_; lean_object* v_res_2130_; 
v_useAfter_boxed_2129_ = lean_unbox(v_useAfter_2121_);
{
struct lean_results_1 _res = l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(v_useAfter_boxed_2129_, v_g_u2080_2122_, v_i_u2081_2123_, v_a_2124_, v_a_2125_, v_a_2126_, v_a_2127_);
v_res_2130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2130_, 0, _res.v0);
}
lean_dec(v_a_2127_);
lean_dec_ref(v_a_2126_);
lean_dec(v_a_2125_);
lean_dec_ref(v_a_2124_);
return v_res_2130_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(lean_object* v_opts_2131_, lean_object* v_opt_2132_){
_start:
{
lean_object* v_name_2133_; lean_object* v_defValue_2134_; lean_object* v_map_2135_; lean_object* v___x_2136_; 
v_name_2133_ = lean_ctor_get(v_opt_2132_, 0);
v_defValue_2134_ = lean_ctor_get(v_opt_2132_, 1);
v_map_2135_ = lean_ctor_get(v_opts_2131_, 0);
v___x_2136_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2135_, v_name_2133_);
if (!lean_is_scalar(v___x_2136_))
{
lean_object* v_val_2138_; 
v_val_2138_ = lean_ctor_get(v___x_2136_, 0);
lean_inc(v_val_2138_);
lean_dec_ref_known(v___x_2136_, 1);
if (lean_obj_tag(v_val_2138_) == 1)
{
uint8_t v_v_2139_; 
v_v_2139_ = lean_ctor_get_uint8(v_val_2138_, 0);
lean_dec_ref_known(v_val_2138_, 0);
return v_v_2139_;
}
else
{
uint8_t v___x_2140_; 
lean_dec(v_val_2138_);
v___x_2140_ = lean_unbox(v_defValue_2134_);
return v___x_2140_;
}
}
else
{
uint8_t v___x_2137_; 
v___x_2137_ = lean_unbox(v_defValue_2134_);
return v___x_2137_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0___boxed(lean_object* v_opts_2141_, lean_object* v_opt_2142_){
_start:
{
uint8_t v_res_2143_; lean_object* v_r_2144_; 
v_res_2143_ = l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(v_opts_2141_, v_opt_2142_);
lean_dec_ref(v_opt_2142_);
lean_dec_ref(v_opts_2141_);
v_r_2144_ = lean_box(v_res_2143_);
return v_r_2144_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(lean_object* v_x_2145_, lean_object* v_x_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
if (!lean_is_scalar(v_x_2146_))
{
lean_object* v_head_2153_; lean_object* v_tail_2154_; lean_object* v___x_2155_; lean_object* v___y_2156_; uint8_t v___y_2157_; 
v_head_2153_ = lean_ctor_get(v_x_2146_, 0);
lean_inc_n(v_head_2153_, 2);
v_tail_2154_ = lean_ctor_get(v_x_2146_, 1);
lean_inc(v_tail_2154_);
lean_dec_ref_known(v_x_2146_, 2);
v___x_2155_ = l_Lean_Expr_mvar___override(v_head_2153_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___x_2155_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_);
v___y_2156_ = _res.v0;
v___y_2157_ = _res.v1;
}
if (v___y_2157_ == 0)
{
lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2158_ = l_Lean_MVarIdSet_ofArray(v___y_2156_);
lean_dec(v___y_2156_);
v___x_2159_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_head_2153_, v___x_2158_, v_x_2145_);
v_x_2145_ = v___x_2159_;
v_x_2146_ = v_tail_2154_;
goto _start;
}
else
{
uint8_t v_tag_2162_; 
lean_dec(v_tail_2154_);
lean_dec(v_head_2153_);
lean_dec(v_x_2145_);
v_tag_2162_ = 1;
struct lean_results_1 _res = {v___y_2156_, v_tag_2162_};
return _res;
}
}
else
{
uint8_t v_tag_2152_; 
v_tag_2152_ = 0;
struct lean_results_1 _res = {v_x_2145_, v_tag_2152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1___boxed(lean_object* v_x_2163_, lean_object* v_x_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v_res_2170_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(v_x_2163_, v_x_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_);
v_res_2170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2170_, 0, _res.v0);
}
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
return v_res_2170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(lean_object* v_lctx_2171_, lean_object* v_localInsts_2172_, lean_object* v_x_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
lean_object* v___y_2179_; uint8_t v___y_2180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2171_, v_localInsts_2172_, v_x_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v___y_2179_ = _res.v0;
v___y_2180_ = _res.v1;
}
if (v___y_2180_ == 0)
{
uint8_t v_tag_2181_; 
v_tag_2181_ = 0;
struct lean_results_1 _res = {v___y_2179_, v_tag_2181_};
return _res;
}
else
{
uint8_t v_tag_2182_; 
v_tag_2182_ = 1;
struct lean_results_1 _res = {v___y_2179_, v_tag_2182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg___boxed(lean_object* v_lctx_2183_, lean_object* v_localInsts_2184_, lean_object* v_x_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_){
_start:
{
lean_object* v_res_2191_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(v_lctx_2183_, v_localInsts_2184_, v_x_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_);
v_res_2191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2191_, 0, _res.v0);
}
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
return v_res_2191_;
}
}
static lean_object* _init_l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2193_ = ((lean_object*)(l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0));
v___x_2194_ = l_Lean_stringToMessageData(v___x_2193_);
return v___x_2194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(lean_object* v_goal_2195_, lean_object* v_action_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_){
_start:
{
lean_object* v___x_2202_; lean_object* v_mctx_2203_; lean_object* v___x_2204_; 
v___x_2202_ = lean_st_ref_get(v___y_2198_);
v_mctx_2203_ = lean_ctor_get(v___x_2202_, 0);
lean_inc_ref(v_mctx_2203_);
lean_dec(v___x_2202_);
v___x_2204_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2203_, v_goal_2195_);
lean_dec_ref(v_mctx_2203_);
if (lean_obj_tag(v___x_2204_) == 1)
{
lean_object* v_val_2205_; lean_object* v_lctx_2206_; lean_object* v_localInstances_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v_fst_2212_; lean_object* v___x_2213_; 
lean_dec(v_goal_2195_);
v_val_2205_ = lean_ctor_get(v___x_2204_, 0);
lean_inc(v_val_2205_);
lean_dec_ref_known(v___x_2204_, 1);
v_lctx_2206_ = lean_ctor_get(v_val_2205_, 1);
v_localInstances_2207_ = lean_ctor_get(v_val_2205_, 4);
lean_inc_ref(v_localInstances_2207_);
v___x_2208_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2199_);
v___x_2209_ = lean_box(1);
v___x_2210_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2208_);
lean_ctor_set(v___x_2210_, 1, v___x_2209_);
lean_ctor_set(v___x_2210_, 2, v___x_2209_);
lean_inc_ref(v_lctx_2206_);
v___x_2211_ = l_Lean_LocalContext_sanitizeNames(v_lctx_2206_, v___x_2210_);
v_fst_2212_ = lean_ctor_get(v___x_2211_, 0);
lean_inc_n(v_fst_2212_, 2);
lean_dec_ref(v___x_2211_);
v___x_2213_ = lean_apply_2(v_action_2196_, v_fst_2212_, v_val_2205_);
return l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(v_fst_2212_, v_localInstances_2207_, v___x_2213_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_);
}
else
{
lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
lean_dec(v___x_2204_);
lean_dec_ref(v_action_2196_);
v___x_2216_ = lean_obj_once(&l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1, &l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1_once, _init_l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1);
v___x_2217_ = l_Lean_MessageData_ofName(v_goal_2195_);
v___x_2218_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2218_, 0, v___x_2216_);
lean_ctor_set(v___x_2218_, 1, v___x_2217_);
return l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_2218_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___boxed(lean_object* v_goal_2221_, lean_object* v_action_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v_res_2228_; 
{
struct lean_results_1 _res = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_goal_2221_, v_action_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_);
v_res_2228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2228_, 0, _res.v0);
}
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
return v_res_2228_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(lean_object* v___x_2229_, lean_object* v_x_2230_){
_start:
{
if (!lean_is_scalar(v_x_2230_))
{
lean_object* v_head_2232_; lean_object* v_tail_2233_; uint8_t v___x_2234_; 
v_head_2232_ = lean_ctor_get(v_x_2230_, 0);
v_tail_2233_ = lean_ctor_get(v_x_2230_, 1);
v___x_2234_ = l_Lean_instBEqMVarId_beq(v_head_2232_, v___x_2229_);
if (v___x_2234_ == 0)
{
v_x_2230_ = v_tail_2233_;
goto _start;
}
else
{
return v___x_2234_;
}
}
else
{
uint8_t v___x_2231_; 
v___x_2231_ = 0;
return v___x_2231_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4___boxed(lean_object* v___x_2236_, lean_object* v_x_2237_){
_start:
{
uint8_t v_res_2238_; lean_object* v_r_2239_; 
v_res_2238_ = l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(v___x_2236_, v_x_2237_);
lean_dec(v_x_2237_);
lean_dec(v___x_2236_);
v_r_2239_ = lean_box(v_res_2238_);
return v_r_2239_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(lean_object* v_t_2240_, lean_object* v_k_2241_){
_start:
{
if (!lean_is_scalar(v_t_2240_))
{
lean_object* v_k_2242_; lean_object* v_v_2243_; lean_object* v_l_2244_; lean_object* v_r_2245_; uint8_t v___x_2246_; 
v_k_2242_ = lean_ctor_get(v_t_2240_, 1);
v_v_2243_ = lean_ctor_get(v_t_2240_, 2);
v_l_2244_ = lean_ctor_get(v_t_2240_, 3);
v_r_2245_ = lean_ctor_get(v_t_2240_, 4);
v___x_2246_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2241_, v_k_2242_);
switch(v___x_2246_)
{
case 0:
{
v_t_2240_ = v_l_2244_;
goto _start;
}
case 1:
{
lean_object* v___x_2248_; 
lean_inc(v_v_2243_);
v___x_2248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2248_, 0, v_v_2243_);
return v___x_2248_;
}
case 2:
{
v_t_2240_ = v_r_2245_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2250_; 
v___x_2250_ = lean_box(0);
return v___x_2250_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg___boxed(lean_object* v_t_2251_, lean_object* v_k_2252_){
_start:
{
lean_object* v_res_2253_; 
v_res_2253_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(v_t_2251_, v_k_2252_);
lean_dec(v_k_2252_);
lean_dec(v_t_2251_);
return v_res_2253_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(lean_object* v_k_2254_, lean_object* v_t_2255_){
_start:
{
if (!lean_is_scalar(v_t_2255_))
{
lean_object* v_k_2256_; lean_object* v_l_2257_; lean_object* v_r_2258_; uint8_t v___x_2259_; 
v_k_2256_ = lean_ctor_get(v_t_2255_, 1);
v_l_2257_ = lean_ctor_get(v_t_2255_, 3);
v_r_2258_ = lean_ctor_get(v_t_2255_, 4);
v___x_2259_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2254_, v_k_2256_);
switch(v___x_2259_)
{
case 0:
{
v_t_2255_ = v_l_2257_;
goto _start;
}
case 1:
{
uint8_t v___x_2261_; 
v___x_2261_ = 1;
return v___x_2261_;
}
case 2:
{
v_t_2255_ = v_r_2258_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2263_; 
v___x_2263_ = 0;
return v___x_2263_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg___boxed(lean_object* v_k_2264_, lean_object* v_t_2265_){
_start:
{
uint8_t v_res_2266_; lean_object* v_r_2267_; 
v_res_2266_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(v_k_2264_, v_t_2265_);
lean_dec(v_t_2265_);
lean_dec(v_k_2264_);
v_r_2267_ = lean_box(v_res_2266_);
return v_r_2267_;
}
}
LEAN_EXPORT uint8_t l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(lean_object* v_a_2268_, uint8_t v___x_2269_, lean_object* v_before_2270_, lean_object* v_after_2271_){
_start:
{
lean_object* v___x_2272_; 
v___x_2272_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(v_a_2268_, v_before_2270_);
if (!lean_is_scalar(v___x_2272_))
{
lean_object* v_val_2273_; uint8_t v___x_2274_; 
v_val_2273_ = lean_ctor_get(v___x_2272_, 0);
lean_inc(v_val_2273_);
lean_dec_ref_known(v___x_2272_, 1);
v___x_2274_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(v_after_2271_, v_val_2273_);
lean_dec(v_val_2273_);
return v___x_2274_;
}
else
{
return v___x_2269_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0___boxed(lean_object* v_a_2275_, lean_object* v___x_2276_, lean_object* v_before_2277_, lean_object* v_after_2278_){
_start:
{
uint8_t v___x_2585__boxed_2279_; uint8_t v_res_2280_; lean_object* v_r_2281_; 
v___x_2585__boxed_2279_ = lean_unbox(v___x_2276_);
v_res_2280_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(v_a_2275_, v___x_2585__boxed_2279_, v_before_2277_, v_after_2278_);
lean_dec(v_after_2278_);
lean_dec(v_before_2277_);
lean_dec(v_a_2275_);
v_r_2281_ = lean_box(v_res_2280_);
return v_r_2281_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(uint8_t v_useAfter_2282_, lean_object* v_a_2283_, lean_object* v___x_2284_, lean_object* v_x_2285_){
_start:
{
if (!lean_is_scalar(v_x_2285_))
{
lean_object* v_head_2287_; lean_object* v_tail_2288_; uint8_t v___y_2290_; uint8_t v___x_2293_; 
v_head_2287_ = lean_ctor_get(v_x_2285_, 0);
v_tail_2288_ = lean_ctor_get(v_x_2285_, 1);
v___x_2293_ = 0;
if (v_useAfter_2282_ == 0)
{
uint8_t v___x_2294_; 
v___x_2294_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(v_a_2283_, v___x_2293_, v___x_2284_, v_head_2287_);
v___y_2290_ = v___x_2294_;
goto v___jp_2289_;
}
else
{
uint8_t v___x_2295_; 
v___x_2295_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(v_a_2283_, v___x_2293_, v_head_2287_, v___x_2284_);
v___y_2290_ = v___x_2295_;
goto v___jp_2289_;
}
v___jp_2289_:
{
if (v___y_2290_ == 0)
{
v_x_2285_ = v_tail_2288_;
goto _start;
}
else
{
lean_object* v___x_2292_; 
lean_inc(v_head_2287_);
v___x_2292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2292_, 0, v_head_2287_);
return v___x_2292_;
}
}
}
else
{
lean_object* v___x_2286_; 
v___x_2286_ = lean_box(0);
return v___x_2286_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___boxed(lean_object* v_useAfter_2296_, lean_object* v_a_2297_, lean_object* v___x_2298_, lean_object* v_x_2299_){
_start:
{
uint8_t v_useAfter_boxed_2300_; lean_object* v_res_2301_; 
v_useAfter_boxed_2300_ = lean_unbox(v_useAfter_2296_);
v_res_2301_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(v_useAfter_boxed_2300_, v_a_2297_, v___x_2298_, v_x_2299_);
lean_dec(v_x_2299_);
lean_dec(v___x_2298_);
lean_dec(v_a_2297_);
return v_res_2301_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0(lean_object* v_mvarId_2302_, lean_object* v___y_2303_, uint8_t v_useAfter_2304_, lean_object* v_a_2305_, lean_object* v_v_2306_, uint8_t v___x_2307_, lean_object* v_toInteractiveGoalCore_2308_, lean_object* v_userName_x3f_2309_, lean_object* v_goalPrefix_2310_, lean_object* v_isInserted_x3f_2311_, lean_object* v_isRemoved_x3f_2312_, lean_object* v___lctx_u2081_2313_, lean_object* v___md_u2081_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_){
_start:
{
uint8_t v___x_2320_; 
v___x_2320_ = l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(v_mvarId_2302_, v___y_2303_);
if (v___x_2320_ == 0)
{
lean_object* v___x_2321_; 
v___x_2321_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(v_useAfter_2304_, v_a_2305_, v_mvarId_2302_, v___y_2303_);
if (lean_obj_tag(v___x_2321_) == 1)
{
lean_object* v_val_2322_; 
lean_dec(v_isRemoved_x3f_2312_);
lean_dec(v_isInserted_x3f_2311_);
lean_dec_ref(v_goalPrefix_2310_);
lean_dec(v_userName_x3f_2309_);
lean_dec_ref(v_toInteractiveGoalCore_2308_);
lean_dec(v_mvarId_2302_);
v_val_2322_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_val_2322_);
lean_dec_ref_known(v___x_2321_, 1);
return l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(v_useAfter_2304_, v_val_2322_, v_v_2306_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_);
}
else
{
lean_dec(v___x_2321_);
lean_dec(v_v_2306_);
if (v_useAfter_2304_ == 0)
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v_tag_2328_; 
lean_dec(v_isRemoved_x3f_2312_);
v___x_2325_ = lean_box(v___x_2307_);
v___x_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2325_);
v___x_2327_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2327_, 0, v_toInteractiveGoalCore_2308_);
lean_ctor_set(v___x_2327_, 1, v_userName_x3f_2309_);
lean_ctor_set(v___x_2327_, 2, v_goalPrefix_2310_);
lean_ctor_set(v___x_2327_, 3, v_mvarId_2302_);
lean_ctor_set(v___x_2327_, 4, v_isInserted_x3f_2311_);
lean_ctor_set(v___x_2327_, 5, v___x_2326_);
v_tag_2328_ = 0;
struct lean_results_1 _res = {v___x_2327_, v_tag_2328_};
return _res;
}
else
{
lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v_tag_2332_; 
lean_dec(v_isInserted_x3f_2311_);
v___x_2329_ = lean_box(v___x_2307_);
v___x_2330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2330_, 0, v___x_2329_);
v___x_2331_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2331_, 0, v_toInteractiveGoalCore_2308_);
lean_ctor_set(v___x_2331_, 1, v_userName_x3f_2309_);
lean_ctor_set(v___x_2331_, 2, v_goalPrefix_2310_);
lean_ctor_set(v___x_2331_, 3, v_mvarId_2302_);
lean_ctor_set(v___x_2331_, 4, v___x_2330_);
lean_ctor_set(v___x_2331_, 5, v_isRemoved_x3f_2312_);
v_tag_2332_ = 0;
struct lean_results_1 _res = {v___x_2331_, v_tag_2332_};
return _res;
}
}
}
else
{
lean_object* v___x_2333_; lean_object* v___x_2334_; uint8_t v_tag_2335_; 
lean_dec(v_isInserted_x3f_2311_);
lean_dec(v_v_2306_);
v___x_2333_ = lean_box(0);
v___x_2334_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2334_, 0, v_toInteractiveGoalCore_2308_);
lean_ctor_set(v___x_2334_, 1, v_userName_x3f_2309_);
lean_ctor_set(v___x_2334_, 2, v_goalPrefix_2310_);
lean_ctor_set(v___x_2334_, 3, v_mvarId_2302_);
lean_ctor_set(v___x_2334_, 4, v___x_2333_);
lean_ctor_set(v___x_2334_, 5, v_isRemoved_x3f_2312_);
v_tag_2335_ = 0;
struct lean_results_1 _res = {v___x_2334_, v_tag_2335_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed(lean_object** _args){
lean_object* v_mvarId_2336_ = _args[0];
lean_object* v___y_2337_ = _args[1];
lean_object* v_useAfter_2338_ = _args[2];
lean_object* v_a_2339_ = _args[3];
lean_object* v_v_2340_ = _args[4];
lean_object* v___x_2341_ = _args[5];
lean_object* v_toInteractiveGoalCore_2342_ = _args[6];
lean_object* v_userName_x3f_2343_ = _args[7];
lean_object* v_goalPrefix_2344_ = _args[8];
lean_object* v_isInserted_x3f_2345_ = _args[9];
lean_object* v_isRemoved_x3f_2346_ = _args[10];
lean_object* v___lctx_u2081_2347_ = _args[11];
lean_object* v___md_u2081_2348_ = _args[12];
lean_object* v___y_2349_ = _args[13];
lean_object* v___y_2350_ = _args[14];
lean_object* v___y_2351_ = _args[15];
lean_object* v___y_2352_ = _args[16];
lean_object* v___y_2353_ = _args[17];
_start:
{
uint8_t v_useAfter_boxed_2354_; uint8_t v___x_2632__boxed_2355_; lean_object* v_res_2356_; 
v_useAfter_boxed_2354_ = lean_unbox(v_useAfter_2338_);
v___x_2632__boxed_2355_ = lean_unbox(v___x_2341_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0(v_mvarId_2336_, v___y_2337_, v_useAfter_boxed_2354_, v_a_2339_, v_v_2340_, v___x_2632__boxed_2355_, v_toInteractiveGoalCore_2342_, v_userName_x3f_2343_, v_goalPrefix_2344_, v_isInserted_x3f_2345_, v_isRemoved_x3f_2346_, v___lctx_u2081_2347_, v___md_u2081_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
v_res_2356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2356_, 0, _res.v0);
}
lean_dec(v___y_2352_);
lean_dec_ref(v___y_2351_);
lean_dec(v___y_2350_);
lean_dec_ref(v___y_2349_);
lean_dec_ref(v___md_u2081_2348_);
lean_dec_ref(v___lctx_u2081_2347_);
lean_dec(v_a_2339_);
lean_dec(v___y_2337_);
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(lean_object* v___y_2357_, uint8_t v_useAfter_2358_, lean_object* v_a_2359_, uint8_t v___x_2360_, size_t v_sz_2361_, size_t v_i_2362_, lean_object* v_bs_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_){
_start:
{
uint8_t v___x_2369_; 
v___x_2369_ = lean_usize_dec_lt(v_i_2362_, v_sz_2361_);
if (v___x_2369_ == 0)
{
uint8_t v_tag_2370_; 
lean_dec(v_a_2359_);
lean_dec(v___y_2357_);
v_tag_2370_ = 0;
struct lean_results_1 _res = {v_bs_2363_, v_tag_2370_};
return _res;
}
else
{
lean_object* v_v_2371_; lean_object* v_toInteractiveGoalCore_2372_; lean_object* v_userName_x3f_2373_; lean_object* v_goalPrefix_2374_; lean_object* v_mvarId_2375_; lean_object* v_isInserted_x3f_2376_; lean_object* v_isRemoved_x3f_2377_; lean_object* v___x_2378_; lean_object* v_bs_x27_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___f_2382_; lean_object* v___y_2383_; uint8_t v___y_2384_; 
v_v_2371_ = lean_array_uget(v_bs_2363_, v_i_2362_);
v_toInteractiveGoalCore_2372_ = lean_ctor_get(v_v_2371_, 0);
lean_inc_ref(v_toInteractiveGoalCore_2372_);
v_userName_x3f_2373_ = lean_ctor_get(v_v_2371_, 1);
lean_inc(v_userName_x3f_2373_);
v_goalPrefix_2374_ = lean_ctor_get(v_v_2371_, 2);
lean_inc_ref(v_goalPrefix_2374_);
v_mvarId_2375_ = lean_ctor_get(v_v_2371_, 3);
lean_inc_n(v_mvarId_2375_, 2);
v_isInserted_x3f_2376_ = lean_ctor_get(v_v_2371_, 4);
lean_inc(v_isInserted_x3f_2376_);
v_isRemoved_x3f_2377_ = lean_ctor_get(v_v_2371_, 5);
lean_inc(v_isRemoved_x3f_2377_);
v___x_2378_ = lean_unsigned_to_nat(0u);
v_bs_x27_2379_ = lean_array_uset(v_bs_2363_, v_i_2362_, v___x_2378_);
v___x_2380_ = lean_box(v_useAfter_2358_);
v___x_2381_ = lean_box(v___x_2360_);
lean_inc(v_a_2359_);
lean_inc(v___y_2357_);
v___f_2382_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed), 18, 11);
lean_closure_set(v___f_2382_, 0, v_mvarId_2375_);
lean_closure_set(v___f_2382_, 1, v___y_2357_);
lean_closure_set(v___f_2382_, 2, v___x_2380_);
lean_closure_set(v___f_2382_, 3, v_a_2359_);
lean_closure_set(v___f_2382_, 4, v_v_2371_);
lean_closure_set(v___f_2382_, 5, v___x_2381_);
lean_closure_set(v___f_2382_, 6, v_toInteractiveGoalCore_2372_);
lean_closure_set(v___f_2382_, 7, v_userName_x3f_2373_);
lean_closure_set(v___f_2382_, 8, v_goalPrefix_2374_);
lean_closure_set(v___f_2382_, 9, v_isInserted_x3f_2376_);
lean_closure_set(v___f_2382_, 10, v_isRemoved_x3f_2377_);
{
struct lean_results_1 _res = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_mvarId_2375_, v___f_2382_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
if (v___y_2384_ == 0)
{
size_t v___x_2385_; size_t v___x_2386_; lean_object* v___x_2387_; 
v___x_2385_ = ((size_t)1ULL);
v___x_2386_ = lean_usize_add(v_i_2362_, v___x_2385_);
v___x_2387_ = lean_array_uset(v_bs_x27_2379_, v_i_2362_, v___y_2383_);
v_i_2362_ = v___x_2386_;
v_bs_2363_ = v___x_2387_;
goto _start;
}
else
{
uint8_t v_tag_2390_; 
lean_dec_ref(v_bs_x27_2379_);
lean_dec(v_a_2359_);
lean_dec(v___y_2357_);
v_tag_2390_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2390_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8___boxed(lean_object* v___y_2391_, lean_object* v_useAfter_2392_, lean_object* v_a_2393_, lean_object* v___x_2394_, lean_object* v_sz_2395_, lean_object* v_i_2396_, lean_object* v_bs_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_){
_start:
{
uint8_t v_useAfter_boxed_2403_; uint8_t v___x_2694__boxed_2404_; size_t v_sz_boxed_2405_; size_t v_i_boxed_2406_; lean_object* v_res_2407_; 
v_useAfter_boxed_2403_ = lean_unbox(v_useAfter_2392_);
v___x_2694__boxed_2404_ = lean_unbox(v___x_2394_);
v_sz_boxed_2405_ = lean_unbox_usize(v_sz_2395_);
lean_dec(v_sz_2395_);
v_i_boxed_2406_ = lean_unbox_usize(v_i_2396_);
lean_dec(v_i_2396_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(v___y_2391_, v_useAfter_boxed_2403_, v_a_2393_, v___x_2694__boxed_2404_, v_sz_boxed_2405_, v_i_boxed_2406_, v_bs_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_);
v_res_2407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2407_, 0, _res.v0);
}
lean_dec(v___y_2401_);
lean_dec_ref(v___y_2400_);
lean_dec(v___y_2399_);
lean_dec_ref(v___y_2398_);
return v_res_2407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(uint8_t v_useAfter_2408_, lean_object* v_a_2409_, lean_object* v___y_2410_, uint8_t v___x_2411_, size_t v_sz_2412_, size_t v_i_2413_, lean_object* v_bs_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
uint8_t v___x_2420_; 
v___x_2420_ = lean_usize_dec_lt(v_i_2413_, v_sz_2412_);
if (v___x_2420_ == 0)
{
uint8_t v_tag_2421_; 
lean_dec(v___y_2410_);
lean_dec(v_a_2409_);
v_tag_2421_ = 0;
struct lean_results_1 _res = {v_bs_2414_, v_tag_2421_};
return _res;
}
else
{
lean_object* v_v_2422_; lean_object* v_toInteractiveGoalCore_2423_; lean_object* v_userName_x3f_2424_; lean_object* v_goalPrefix_2425_; lean_object* v_mvarId_2426_; lean_object* v_isInserted_x3f_2427_; lean_object* v_isRemoved_x3f_2428_; lean_object* v___x_2429_; lean_object* v_bs_x27_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___f_2433_; lean_object* v___y_2434_; uint8_t v___y_2435_; 
v_v_2422_ = lean_array_uget(v_bs_2414_, v_i_2413_);
v_toInteractiveGoalCore_2423_ = lean_ctor_get(v_v_2422_, 0);
lean_inc_ref(v_toInteractiveGoalCore_2423_);
v_userName_x3f_2424_ = lean_ctor_get(v_v_2422_, 1);
lean_inc(v_userName_x3f_2424_);
v_goalPrefix_2425_ = lean_ctor_get(v_v_2422_, 2);
lean_inc_ref(v_goalPrefix_2425_);
v_mvarId_2426_ = lean_ctor_get(v_v_2422_, 3);
lean_inc_n(v_mvarId_2426_, 2);
v_isInserted_x3f_2427_ = lean_ctor_get(v_v_2422_, 4);
lean_inc(v_isInserted_x3f_2427_);
v_isRemoved_x3f_2428_ = lean_ctor_get(v_v_2422_, 5);
lean_inc(v_isRemoved_x3f_2428_);
v___x_2429_ = lean_unsigned_to_nat(0u);
v_bs_x27_2430_ = lean_array_uset(v_bs_2414_, v_i_2413_, v___x_2429_);
v___x_2431_ = lean_box(v_useAfter_2408_);
v___x_2432_ = lean_box(v___x_2411_);
lean_inc(v_a_2409_);
lean_inc(v___y_2410_);
v___f_2433_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed), 18, 11);
lean_closure_set(v___f_2433_, 0, v_mvarId_2426_);
lean_closure_set(v___f_2433_, 1, v___y_2410_);
lean_closure_set(v___f_2433_, 2, v___x_2431_);
lean_closure_set(v___f_2433_, 3, v_a_2409_);
lean_closure_set(v___f_2433_, 4, v_v_2422_);
lean_closure_set(v___f_2433_, 5, v___x_2432_);
lean_closure_set(v___f_2433_, 6, v_toInteractiveGoalCore_2423_);
lean_closure_set(v___f_2433_, 7, v_userName_x3f_2424_);
lean_closure_set(v___f_2433_, 8, v_goalPrefix_2425_);
lean_closure_set(v___f_2433_, 9, v_isInserted_x3f_2427_);
lean_closure_set(v___f_2433_, 10, v_isRemoved_x3f_2428_);
{
struct lean_results_1 _res = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_mvarId_2426_, v___f_2433_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
if (v___y_2435_ == 0)
{
size_t v___x_2436_; size_t v___x_2437_; lean_object* v___x_2438_; 
v___x_2436_ = ((size_t)1ULL);
v___x_2437_ = lean_usize_add(v_i_2413_, v___x_2436_);
v___x_2438_ = lean_array_uset(v_bs_x27_2430_, v_i_2413_, v___y_2434_);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(v___y_2410_, v_useAfter_2408_, v_a_2409_, v___x_2411_, v_sz_2412_, v___x_2437_, v___x_2438_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
}
else
{
uint8_t v_tag_2441_; 
lean_dec_ref(v_bs_x27_2430_);
lean_dec(v___y_2410_);
lean_dec(v_a_2409_);
v_tag_2441_ = 1;
struct lean_results_1 _res = {v___y_2434_, v_tag_2441_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___boxed(lean_object* v_useAfter_2442_, lean_object* v_a_2443_, lean_object* v___y_2444_, lean_object* v___x_2445_, lean_object* v_sz_2446_, lean_object* v_i_2447_, lean_object* v_bs_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
uint8_t v_useAfter_boxed_2454_; uint8_t v___x_2752__boxed_2455_; size_t v_sz_boxed_2456_; size_t v_i_boxed_2457_; lean_object* v_res_2458_; 
v_useAfter_boxed_2454_ = lean_unbox(v_useAfter_2442_);
v___x_2752__boxed_2455_ = lean_unbox(v___x_2445_);
v_sz_boxed_2456_ = lean_unbox_usize(v_sz_2446_);
lean_dec(v_sz_2446_);
v_i_boxed_2457_ = lean_unbox_usize(v_i_2447_);
lean_dec(v_i_2447_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(v_useAfter_boxed_2454_, v_a_2443_, v___y_2444_, v___x_2752__boxed_2455_, v_sz_boxed_2456_, v_i_boxed_2457_, v_bs_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_);
v_res_2458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2458_, 0, _res.v0);
}
lean_dec(v___y_2452_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
return v_res_2458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_diffInteractiveGoals(uint8_t v_useAfter_2459_, lean_object* v_info_2460_, lean_object* v_igs_u2081_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_){
_start:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; uint8_t v___x_2469_; lean_object* v___y_2471_; 
v___x_2467_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2464_);
v___x_2468_ = l___private_Lean_Widget_Diff_0__Lean_Widget_showTacticDiff;
v___x_2469_ = l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(v___x_2467_, v___x_2468_);
lean_dec_ref(v___x_2467_);
if (v___x_2469_ == 0)
{
uint8_t v_tag_2483_; 
lean_dec_ref(v_info_2460_);
v_tag_2483_ = 0;
struct lean_results_1 _res = {v_igs_u2081_2461_, v_tag_2483_};
return _res;
}
else
{
if (v_useAfter_2459_ == 0)
{
lean_object* v_goalsAfter_2484_; 
v_goalsAfter_2484_ = lean_ctor_get(v_info_2460_, 4);
lean_inc(v_goalsAfter_2484_);
v___y_2471_ = v_goalsAfter_2484_;
goto v___jp_2470_;
}
else
{
lean_object* v_goalsBefore_2485_; 
v_goalsBefore_2485_ = lean_ctor_get(v_info_2460_, 2);
lean_inc(v_goalsBefore_2485_);
v___y_2471_ = v_goalsBefore_2485_;
goto v___jp_2470_;
}
}
v___jp_2470_:
{
lean_object* v_goalsBefore_2472_; lean_object* v___x_2473_; lean_object* v___y_2474_; uint8_t v___y_2475_; 
v_goalsBefore_2472_ = lean_ctor_get(v_info_2460_, 2);
lean_inc(v_goalsBefore_2472_);
lean_dec_ref(v_info_2460_);
v___x_2473_ = lean_box(1);
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(v___x_2473_, v_goalsBefore_2472_, v_a_2462_, v_a_2463_, v_a_2464_, v_a_2465_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
size_t v_sz_2476_; size_t v___x_2477_; lean_object* v___y_2478_; uint8_t v___y_2479_; 
v_sz_2476_ = lean_array_size(v_igs_u2081_2461_);
v___x_2477_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(v_useAfter_2459_, v___y_2474_, v___y_2471_, v___x_2469_, v_sz_2476_, v___x_2477_, v_igs_u2081_2461_, v_a_2462_, v_a_2463_, v_a_2464_, v_a_2465_);
v___y_2478_ = _res.v0;
v___y_2479_ = _res.v1;
}
if (v___y_2479_ == 0)
{
uint8_t v_tag_2480_; 
v_tag_2480_ = 0;
struct lean_results_1 _res = {v___y_2478_, v_tag_2480_};
return _res;
}
else
{
uint8_t v_tag_2481_; 
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2478_, v_tag_2481_};
return _res;
}
}
else
{
uint8_t v_tag_2482_; 
lean_dec(v___y_2471_);
lean_dec_ref(v_igs_u2081_2461_);
v_tag_2482_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2482_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_diffInteractiveGoals___boxed(lean_object* v_useAfter_2486_, lean_object* v_info_2487_, lean_object* v_igs_u2081_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_){
_start:
{
uint8_t v_useAfter_boxed_2494_; lean_object* v_res_2495_; 
v_useAfter_boxed_2494_ = lean_unbox(v_useAfter_2486_);
{
struct lean_results_1 _res = l_Lean_Widget_diffInteractiveGoals(v_useAfter_boxed_2494_, v_info_2487_, v_igs_u2081_2488_, v_a_2489_, v_a_2490_, v_a_2491_, v_a_2492_);
v_res_2495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2495_, 0, _res.v0);
}
lean_dec(v_a_2492_);
lean_dec_ref(v_a_2491_);
lean_dec(v_a_2490_);
lean_dec_ref(v_a_2489_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2(lean_object* v_00_u03b4_2496_, lean_object* v_t_2497_, lean_object* v_k_2498_){
_start:
{
lean_object* v___x_2499_; 
v___x_2499_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(v_t_2497_, v_k_2498_);
return v___x_2499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___boxed(lean_object* v_00_u03b4_2500_, lean_object* v_t_2501_, lean_object* v_k_2502_){
_start:
{
lean_object* v_res_2503_; 
v_res_2503_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2(v_00_u03b4_2500_, v_t_2501_, v_k_2502_);
lean_dec(v_k_2502_);
lean_dec(v_t_2501_);
return v_res_2503_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3(lean_object* v_00_u03b2_2504_, lean_object* v_k_2505_, lean_object* v_t_2506_){
_start:
{
uint8_t v___x_2507_; 
v___x_2507_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(v_k_2505_, v_t_2506_);
return v___x_2507_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___boxed(lean_object* v_00_u03b2_2508_, lean_object* v_k_2509_, lean_object* v_t_2510_){
_start:
{
uint8_t v_res_2511_; lean_object* v_r_2512_; 
v_res_2511_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3(v_00_u03b2_2508_, v_k_2509_, v_t_2510_);
lean_dec(v_t_2510_);
lean_dec(v_k_2509_);
v_r_2512_ = lean_box(v_res_2511_);
return v_r_2512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6(lean_object* v_00_u03b1_2513_, lean_object* v_lctx_2514_, lean_object* v_localInsts_2515_, lean_object* v_x_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(v_lctx_2514_, v_localInsts_2515_, v_x_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___boxed(lean_object* v_00_u03b1_2524_, lean_object* v_lctx_2525_, lean_object* v_localInsts_2526_, lean_object* v_x_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_){
_start:
{
lean_object* v_res_2533_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6(v_00_u03b1_2524_, v_lctx_2525_, v_localInsts_2526_, v_x_2527_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_);
v_res_2533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2533_, 0, _res.v0);
}
lean_dec(v___y_2531_);
lean_dec_ref(v___y_2530_);
lean_dec(v___y_2529_);
lean_dec_ref(v___y_2528_);
return v_res_2533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6(lean_object* v_00_u03b1_2534_, lean_object* v_goal_2535_, lean_object* v_action_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
return l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_goal_2535_, v_action_2536_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___boxed(lean_object* v_00_u03b1_2544_, lean_object* v_goal_2545_, lean_object* v_action_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
lean_object* v_res_2552_; 
{
struct lean_results_1 _res = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6(v_00_u03b1_2544_, v_goal_2545_, v_action_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v_res_2552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2552_, 0, _res.v0);
}
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
return v_res_2552_;
}
}
lean_object* runtime_initialize_Lean_Widget_InteractiveGoal(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Widget_Diff(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Widget_InteractiveGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Widget_Diff_0__Lean_Widget_showTacticDiff = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Widget_Diff_0__Lean_Widget_showTacticDiff);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Widget_Diff(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Widget_InteractiveGoal(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Widget_Diff(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Widget_InteractiveGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_Diff(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Widget_Diff(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Widget_Diff(builtin);
}
#ifdef __cplusplus
}
#endif
