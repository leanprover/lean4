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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object*, lean_object*);
lean_object* l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Meta_getFVarFromUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushNthBindingBody(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getForallBinderNames(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_SubExpr_Pos_pushBindingDomain(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0_value;
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "should not happen"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "internal error: empty fvar list!"};
static const lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0 = (const lean_object*)&l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0_value;
static lean_once_cell_t l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unknown goal "};
static const lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(lean_object*, uint8_t, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(uint8_t, lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_diffInteractiveGoals(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_diffInteractiveGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_19_; 
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_19_ == 0)
{
lean_object* v_unused_20_; 
v_unused_20_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_20_);
v___x_13_ = v___x_11_;
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
else
{
lean_dec(v___x_11_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_15_; lean_object* v___x_17_; 
lean_inc(v_defValue_5_);
v___x_15_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_15_, 0, v_name_1_);
lean_ctor_set(v___x_15_, 1, v_defValue_5_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 0, v___x_15_);
v___x_17_ = v___x_13_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v___x_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
else
{
lean_object* v_a_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_28_; 
lean_dec(v_name_1_);
v_a_21_ = lean_ctor_get(v___x_11_, 0);
v_isSharedCheck_28_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_28_ == 0)
{
v___x_23_ = v___x_11_;
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_a_21_);
lean_dec(v___x_11_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_26_; 
if (v_isShared_24_ == 0)
{
v___x_26_ = v___x_23_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_a_21_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_29_, lean_object* v_decl_30_, lean_object* v_ref_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(v_name_29_, v_decl_30_, v_ref_31_);
lean_dec_ref(v_decl_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_72_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_));
v___x_73_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_));
v___x_74_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_initFn___closed__15_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_));
v___x_75_ = l_Lean_Option_register___at___00__private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4__spec__0(v___x_72_, v___x_73_, v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4____boxed(lean_object* v_a_76_){
_start:
{
lean_object* v_res_77_; 
v_res_77_ = l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_();
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl(uint8_t v_x_78_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_79_ = lean_box(v_x_78_);
v___x_80_ = lean_obj_tag_nat(v___x_79_);
lean_dec(v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl___boxed(lean_object* v_x_81_){
_start:
{
uint8_t v_x_4__boxed_82_; lean_object* v_res_83_; 
v_x_4__boxed_82_ = lean_unbox(v_x_81_);
v_res_83_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorIdx___impl(v_x_4__boxed_82_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg(lean_object* v_k_84_){
_start:
{
lean_inc(v_k_84_);
return v_k_84_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg___boxed(lean_object* v_k_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___redArg(v_k_85_);
lean_dec(v_k_85_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim(lean_object* v_motive_87_, lean_object* v_ctorIdx_88_, uint8_t v_t_89_, lean_object* v_h_90_, lean_object* v_k_91_){
_start:
{
lean_inc(v_k_91_);
return v_k_91_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim___boxed(lean_object* v_motive_92_, lean_object* v_ctorIdx_93_, lean_object* v_t_94_, lean_object* v_h_95_, lean_object* v_k_96_){
_start:
{
uint8_t v_t_boxed_97_; lean_object* v_res_98_; 
v_t_boxed_97_ = lean_unbox(v_t_94_);
v_res_98_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_ctorElim(v_motive_92_, v_ctorIdx_93_, v_t_boxed_97_, v_h_95_, v_k_96_);
lean_dec(v_k_96_);
lean_dec(v_ctorIdx_93_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg(lean_object* v_change_99_){
_start:
{
lean_inc(v_change_99_);
return v_change_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg___boxed(lean_object* v_change_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___redArg(v_change_100_);
lean_dec(v_change_100_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim(lean_object* v_motive_102_, uint8_t v_t_103_, lean_object* v_h_104_, lean_object* v_change_105_){
_start:
{
lean_inc(v_change_105_);
return v_change_105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim___boxed(lean_object* v_motive_106_, lean_object* v_t_107_, lean_object* v_h_108_, lean_object* v_change_109_){
_start:
{
uint8_t v_t_boxed_110_; lean_object* v_res_111_; 
v_t_boxed_110_ = lean_unbox(v_t_107_);
v_res_111_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_change_elim(v_motive_106_, v_t_boxed_110_, v_h_108_, v_change_109_);
lean_dec(v_change_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg(lean_object* v_delete_112_){
_start:
{
lean_inc(v_delete_112_);
return v_delete_112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg___boxed(lean_object* v_delete_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___redArg(v_delete_113_);
lean_dec(v_delete_113_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim(lean_object* v_motive_115_, uint8_t v_t_116_, lean_object* v_h_117_, lean_object* v_delete_118_){
_start:
{
lean_inc(v_delete_118_);
return v_delete_118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim___boxed(lean_object* v_motive_119_, lean_object* v_t_120_, lean_object* v_h_121_, lean_object* v_delete_122_){
_start:
{
uint8_t v_t_boxed_123_; lean_object* v_res_124_; 
v_t_boxed_123_ = lean_unbox(v_t_120_);
v_res_124_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_delete_elim(v_motive_119_, v_t_boxed_123_, v_h_121_, v_delete_122_);
lean_dec(v_delete_122_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg(lean_object* v_insert_125_){
_start:
{
lean_inc(v_insert_125_);
return v_insert_125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg___boxed(lean_object* v_insert_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___redArg(v_insert_126_);
lean_dec(v_insert_126_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim(lean_object* v_motive_128_, uint8_t v_t_129_, lean_object* v_h_130_, lean_object* v_insert_131_){
_start:
{
lean_inc(v_insert_131_);
return v_insert_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim___boxed(lean_object* v_motive_132_, lean_object* v_t_133_, lean_object* v_h_134_, lean_object* v_insert_135_){
_start:
{
uint8_t v_t_boxed_136_; lean_object* v_res_137_; 
v_t_boxed_136_ = lean_unbox(v_t_133_);
v_res_137_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_insert_elim(v_motive_132_, v_t_boxed_136_, v_h_134_, v_insert_135_);
lean_dec(v_insert_135_);
return v_res_137_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(uint8_t v_x_138_, uint8_t v_x_139_){
_start:
{
if (v_x_138_ == 0)
{
switch(v_x_139_)
{
case 0:
{
uint8_t v___x_140_; 
v___x_140_ = 1;
return v___x_140_;
}
case 1:
{
uint8_t v___x_141_; 
v___x_141_ = 3;
return v___x_141_;
}
case 2:
{
uint8_t v___x_142_; 
v___x_142_ = 5;
return v___x_142_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
switch(v_x_139_)
{
case 0:
{
uint8_t v___x_143_; 
v___x_143_ = 0;
return v___x_143_;
}
case 1:
{
uint8_t v___x_144_; 
v___x_144_ = 2;
return v___x_144_;
}
case 2:
{
uint8_t v___x_145_; 
v___x_145_ = 4;
return v___x_145_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag___boxed(lean_object* v_x_146_, lean_object* v_x_147_){
_start:
{
uint8_t v_x_49__boxed_148_; uint8_t v_x_50__boxed_149_; uint8_t v_res_150_; lean_object* v_r_151_; 
v_x_49__boxed_148_ = lean_unbox(v_x_146_);
v_x_50__boxed_149_ = lean_unbox(v_x_147_);
v_res_150_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(v_x_49__boxed_148_, v_x_50__boxed_149_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(uint8_t v_x_155_){
_start:
{
switch(v_x_155_)
{
case 0:
{
lean_object* v___x_156_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__0));
return v___x_156_;
}
case 1:
{
lean_object* v___x_157_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__1));
return v___x_157_;
}
case 2:
{
lean_object* v___x_158_; 
v___x_158_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___closed__2));
return v___x_158_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString___boxed(lean_object* v_x_159_){
_start:
{
uint8_t v_x_31__boxed_160_; lean_object* v_res_161_; 
v_x_31__boxed_160_ = lean_unbox(v_x_159_);
v_res_161_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(v_x_31__boxed_160_);
return v_res_161_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0(lean_object* v_x_167_, lean_object* v_y_168_){
_start:
{
uint8_t v___x_169_; 
v___x_169_ = lean_nat_dec_lt(v_x_167_, v_y_168_);
if (v___x_169_ == 0)
{
uint8_t v___x_170_; 
v___x_170_ = lean_nat_dec_eq(v_x_167_, v_y_168_);
if (v___x_170_ == 0)
{
uint8_t v___x_171_; 
v___x_171_ = 2;
return v___x_171_;
}
else
{
uint8_t v___x_172_; 
v___x_172_ = 1;
return v___x_172_;
}
}
else
{
uint8_t v___x_173_; 
v___x_173_ = 0;
return v___x_173_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0___boxed(lean_object* v_x_174_, lean_object* v_y_175_){
_start:
{
uint8_t v_res_176_; lean_object* v_r_177_; 
v_res_176_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__0(v_x_174_, v_y_175_);
lean_dec(v_y_175_);
lean_dec(v_x_174_);
v_r_177_ = lean_box(v_res_176_);
return v_r_177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1(uint8_t v_b_u2082_178_, lean_object* v_x_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_box(v_b_u2082_178_);
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1___boxed(lean_object* v_b_u2082_182_, lean_object* v_x_183_){
_start:
{
uint8_t v_b_u2082_boxed_184_; lean_object* v_res_185_; 
v_b_u2082_boxed_184_ = lean_unbox(v_b_u2082_182_);
v_res_185_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1(v_b_u2082_boxed_184_, v_x_183_);
lean_dec(v_x_183_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2(lean_object* v___f_186_, lean_object* v_t_187_, lean_object* v_a_188_, uint8_t v_b_u2082_189_){
_start:
{
lean_object* v___x_190_; lean_object* v___f_191_; lean_object* v___x_192_; 
v___x_190_ = lean_box(v_b_u2082_189_);
v___f_191_ = lean_alloc_closure((void*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__1___boxed), 2, 1);
lean_closure_set(v___f_191_, 0, v___x_190_);
v___x_192_ = l_Std_DTreeMap_Internal_Impl_Const_alter___redArg(v___f_186_, v_a_188_, v___f_191_, v_t_187_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2___boxed(lean_object* v___f_193_, lean_object* v_t_194_, lean_object* v_a_195_, lean_object* v_b_u2082_196_){
_start:
{
uint8_t v_b_u2082_boxed_197_; lean_object* v_res_198_; 
v_b_u2082_boxed_197_ = lean_unbox(v_b_u2082_196_);
v_res_198_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__2(v___f_193_, v_t_194_, v_a_195_, v_b_u2082_boxed_197_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instAppendExprDiff___lam__5(lean_object* v___f_199_, lean_object* v___f_200_, lean_object* v_a_201_, lean_object* v_b_202_){
_start:
{
lean_object* v_changesBefore_203_; lean_object* v_changesAfter_204_; lean_object* v_changesBefore_205_; lean_object* v_changesAfter_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_215_; 
v_changesBefore_203_ = lean_ctor_get(v_a_201_, 0);
lean_inc(v_changesBefore_203_);
v_changesAfter_204_ = lean_ctor_get(v_a_201_, 1);
lean_inc(v_changesAfter_204_);
lean_dec_ref(v_a_201_);
v_changesBefore_205_ = lean_ctor_get(v_b_202_, 0);
v_changesAfter_206_ = lean_ctor_get(v_b_202_, 1);
v_isSharedCheck_215_ = !lean_is_exclusive(v_b_202_);
if (v_isSharedCheck_215_ == 0)
{
v___x_208_ = v_b_202_;
v_isShared_209_ = v_isSharedCheck_215_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_changesAfter_206_);
lean_inc(v_changesBefore_205_);
lean_dec(v_b_202_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_215_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_210_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_199_, v_changesBefore_203_, v_changesBefore_205_);
v___x_211_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_200_, v_changesAfter_204_, v_changesAfter_206_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 1, v___x_211_);
lean_ctor_set(v___x_208_, 0, v___x_210_);
v___x_213_ = v___x_208_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___x_211_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0(lean_object* v_x_225_){
_start:
{
lean_object* v_fst_226_; lean_object* v_snd_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v_fst_226_ = lean_ctor_get(v_x_225_, 0);
v_snd_227_ = lean_ctor_get(v_x_225_, 1);
v___x_228_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__0));
v___x_229_ = l_Lean_SubExpr_Pos_toString(v_fst_226_);
v___x_230_ = lean_string_append(v___x_228_, v___x_229_);
lean_dec_ref(v___x_229_);
v___x_231_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__1));
v___x_232_ = lean_string_append(v___x_230_, v___x_231_);
v___x_233_ = lean_unbox(v_snd_227_);
v___x_234_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toString(v___x_233_);
v___x_235_ = lean_string_append(v___x_232_, v___x_234_);
lean_dec_ref(v___x_234_);
v___x_236_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___closed__2));
v___x_237_ = lean_string_append(v___x_235_, v___x_236_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0___boxed(lean_object* v_x_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__0(v_x_238_);
lean_dec_ref(v_x_238_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1(lean_object* v_x1_240_, uint8_t v_x2_241_, lean_object* v_x3_242_){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_243_ = lean_box(v_x2_241_);
v___x_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_244_, 0, v_x1_240_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
v___x_245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v_x3_242_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1___boxed(lean_object* v_x1_246_, lean_object* v_x2_247_, lean_object* v_x3_248_){
_start:
{
uint8_t v_x2_245__boxed_249_; lean_object* v_res_250_; 
v_x2_245__boxed_249_ = lean_unbox(v_x2_247_);
v_res_250_ = l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__1(v_x1_246_, v_x2_245__boxed_249_, v_x3_248_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2(lean_object* v___f_270_, lean_object* v___f_271_, lean_object* v_p_272_){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_273_ = lean_box(0);
v___x_274_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__2___closed__9));
v___x_275_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_274_, v___f_270_, v___x_273_, v_p_272_);
v___x_276_ = l_List_mapTR_loop___redArg(v___f_271_, v___x_275_, v___x_273_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3(lean_object* v_f_279_, lean_object* v___f_280_, lean_object* v_x_281_){
_start:
{
lean_object* v_changesBefore_282_; lean_object* v_changesAfter_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v_changesBefore_282_ = lean_ctor_get(v_x_281_, 0);
lean_inc(v_changesBefore_282_);
v_changesAfter_283_ = lean_ctor_get(v_x_281_, 1);
lean_inc(v_changesAfter_283_);
lean_dec_ref(v_x_281_);
v___x_284_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__0));
lean_inc_ref(v_f_279_);
v___x_285_ = lean_apply_1(v_f_279_, v_changesBefore_282_);
lean_inc_ref(v___f_280_);
v___x_286_ = l_List_toString___redArg(v___f_280_, v___x_285_);
v___x_287_ = lean_string_append(v___x_284_, v___x_286_);
lean_dec_ref(v___x_286_);
v___x_288_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instToStringExprDiff___lam__3___closed__1));
v___x_289_ = lean_string_append(v___x_287_, v___x_288_);
v___x_290_ = lean_apply_1(v_f_279_, v_changesAfter_283_);
v___x_291_ = l_List_toString___redArg(v___f_280_, v___x_290_);
v___x_292_ = lean_string_append(v___x_289_, v___x_291_);
lean_dec_ref(v___x_291_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(lean_object* v_k_303_, lean_object* v_v_304_, lean_object* v_t_305_){
_start:
{
if (!lean_is_scalar(v_t_305_))
{
lean_object* v_size_306_; lean_object* v_k_307_; lean_object* v_v_308_; lean_object* v_l_309_; lean_object* v_r_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_591_; 
v_size_306_ = lean_ctor_get(v_t_305_, 0);
v_k_307_ = lean_ctor_get(v_t_305_, 1);
v_v_308_ = lean_ctor_get(v_t_305_, 2);
v_l_309_ = lean_ctor_get(v_t_305_, 3);
v_r_310_ = lean_ctor_get(v_t_305_, 4);
v_isSharedCheck_591_ = !lean_is_exclusive(v_t_305_);
if (v_isSharedCheck_591_ == 0)
{
v___x_312_ = v_t_305_;
v_isShared_313_ = v_isSharedCheck_591_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_r_310_);
lean_inc(v_l_309_);
lean_inc(v_v_308_);
lean_inc(v_k_307_);
lean_inc(v_size_306_);
lean_dec(v_t_305_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_591_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
uint8_t v___x_314_; 
v___x_314_ = lean_nat_dec_lt(v_k_303_, v_k_307_);
if (v___x_314_ == 0)
{
uint8_t v___x_315_; 
v___x_315_ = lean_nat_dec_eq(v_k_303_, v_k_307_);
if (v___x_315_ == 0)
{
lean_object* v_impl_316_; lean_object* v___x_317_; 
lean_dec(v_size_306_);
v_impl_316_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_k_303_, v_v_304_, v_r_310_);
v___x_317_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_309_))
{
lean_object* v_size_318_; lean_object* v_size_319_; lean_object* v_k_320_; lean_object* v_v_321_; lean_object* v_l_322_; lean_object* v_r_323_; lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v___x_326_; 
v_size_318_ = lean_ctor_get(v_l_309_, 0);
v_size_319_ = lean_ctor_get(v_impl_316_, 0);
v_k_320_ = lean_ctor_get(v_impl_316_, 1);
v_v_321_ = lean_ctor_get(v_impl_316_, 2);
v_l_322_ = lean_ctor_get(v_impl_316_, 3);
lean_inc(v_l_322_);
v_r_323_ = lean_ctor_get(v_impl_316_, 4);
v___x_324_ = lean_unsigned_to_nat(3u);
v___x_325_ = lean_nat_mul(v___x_324_, v_size_318_);
v___x_326_ = lean_nat_dec_lt(v___x_325_, v_size_319_);
lean_dec(v___x_325_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_330_; 
lean_dec(v_l_322_);
v___x_327_ = lean_nat_add(v___x_317_, v_size_318_);
v___x_328_ = lean_nat_add(v___x_327_, v_size_319_);
lean_dec(v___x_327_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_impl_316_);
lean_ctor_set(v___x_312_, 0, v___x_328_);
v___x_330_ = v___x_312_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_331_, 3, v_l_309_);
lean_ctor_set(v_reuseFailAlloc_331_, 4, v_impl_316_);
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
lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_395_; 
lean_inc(v_r_323_);
lean_inc(v_v_321_);
lean_inc(v_k_320_);
lean_inc(v_size_319_);
v_isSharedCheck_395_ = !lean_is_exclusive(v_impl_316_);
if (v_isSharedCheck_395_ == 0)
{
lean_object* v_unused_396_; lean_object* v_unused_397_; lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_396_ = lean_ctor_get(v_impl_316_, 4);
lean_dec(v_unused_396_);
v_unused_397_ = lean_ctor_get(v_impl_316_, 3);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v_impl_316_, 2);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_impl_316_, 1);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_impl_316_, 0);
lean_dec(v_unused_400_);
v___x_333_ = v_impl_316_;
v_isShared_334_ = v_isSharedCheck_395_;
goto v_resetjp_332_;
}
else
{
lean_dec(v_impl_316_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_395_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v_size_335_; lean_object* v_k_336_; lean_object* v_v_337_; lean_object* v_l_338_; lean_object* v_r_339_; lean_object* v_size_340_; lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v_size_335_ = lean_ctor_get(v_l_322_, 0);
v_k_336_ = lean_ctor_get(v_l_322_, 1);
v_v_337_ = lean_ctor_get(v_l_322_, 2);
v_l_338_ = lean_ctor_get(v_l_322_, 3);
v_r_339_ = lean_ctor_get(v_l_322_, 4);
v_size_340_ = lean_ctor_get(v_r_323_, 0);
v___x_341_ = lean_unsigned_to_nat(2u);
v___x_342_ = lean_nat_mul(v___x_341_, v_size_340_);
v___x_343_ = lean_nat_dec_lt(v_size_335_, v___x_342_);
lean_dec(v___x_342_);
if (v___x_343_ == 0)
{
lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_371_; 
lean_inc(v_r_339_);
lean_inc(v_l_338_);
lean_inc(v_v_337_);
lean_inc(v_k_336_);
v_isSharedCheck_371_ = !lean_is_exclusive(v_l_322_);
if (v_isSharedCheck_371_ == 0)
{
lean_object* v_unused_372_; lean_object* v_unused_373_; lean_object* v_unused_374_; lean_object* v_unused_375_; lean_object* v_unused_376_; 
v_unused_372_ = lean_ctor_get(v_l_322_, 4);
lean_dec(v_unused_372_);
v_unused_373_ = lean_ctor_get(v_l_322_, 3);
lean_dec(v_unused_373_);
v_unused_374_ = lean_ctor_get(v_l_322_, 2);
lean_dec(v_unused_374_);
v_unused_375_ = lean_ctor_get(v_l_322_, 1);
lean_dec(v_unused_375_);
v_unused_376_ = lean_ctor_get(v_l_322_, 0);
lean_dec(v_unused_376_);
v___x_345_ = v_l_322_;
v_isShared_346_ = v_isSharedCheck_371_;
goto v_resetjp_344_;
}
else
{
lean_dec(v_l_322_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_371_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___y_350_; lean_object* v___y_351_; lean_object* v___y_352_; lean_object* v___y_361_; 
v___x_347_ = lean_nat_add(v___x_317_, v_size_318_);
v___x_348_ = lean_nat_add(v___x_347_, v_size_319_);
lean_dec(v_size_319_);
if (!lean_is_scalar(v_l_338_))
{
lean_object* v_size_369_; 
v_size_369_ = lean_ctor_get(v_l_338_, 0);
lean_inc(v_size_369_);
v___y_361_ = v_size_369_;
goto v___jp_360_;
}
else
{
lean_object* v___x_370_; 
v___x_370_ = lean_unsigned_to_nat(0u);
v___y_361_ = v___x_370_;
goto v___jp_360_;
}
v___jp_349_:
{
lean_object* v___x_353_; lean_object* v___x_355_; 
v___x_353_ = lean_nat_add(v___y_351_, v___y_352_);
lean_dec(v___y_352_);
lean_dec(v___y_351_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_r_323_);
lean_ctor_set(v___x_345_, 3, v_r_339_);
lean_ctor_set(v___x_345_, 2, v_v_321_);
lean_ctor_set(v___x_345_, 1, v_k_320_);
lean_ctor_set(v___x_345_, 0, v___x_353_);
v___x_355_ = v___x_345_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_k_320_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_v_321_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v_r_339_);
lean_ctor_set(v_reuseFailAlloc_359_, 4, v_r_323_);
v___x_355_ = v_reuseFailAlloc_359_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_357_; 
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 4, v___x_355_);
lean_ctor_set(v___x_333_, 3, v___y_350_);
lean_ctor_set(v___x_333_, 2, v_v_337_);
lean_ctor_set(v___x_333_, 1, v_k_336_);
lean_ctor_set(v___x_333_, 0, v___x_348_);
v___x_357_ = v___x_333_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_348_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v___y_350_);
lean_ctor_set(v_reuseFailAlloc_358_, 4, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
v___jp_360_:
{
lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_362_ = lean_nat_add(v___x_347_, v___y_361_);
lean_dec(v___y_361_);
lean_dec(v___x_347_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_l_338_);
lean_ctor_set(v___x_312_, 0, v___x_362_);
v___x_364_ = v___x_312_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_362_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_368_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_368_, 3, v_l_309_);
lean_ctor_set(v_reuseFailAlloc_368_, 4, v_l_338_);
v___x_364_ = v_reuseFailAlloc_368_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_365_; 
v___x_365_ = lean_nat_add(v___x_317_, v_size_340_);
if (!lean_is_scalar(v_r_339_))
{
lean_object* v_size_366_; 
v_size_366_ = lean_ctor_get(v_r_339_, 0);
lean_inc(v_size_366_);
v___y_350_ = v___x_364_;
v___y_351_ = v___x_365_;
v___y_352_ = v_size_366_;
goto v___jp_349_;
}
else
{
lean_object* v___x_367_; 
v___x_367_ = lean_unsigned_to_nat(0u);
v___y_350_ = v___x_364_;
v___y_351_ = v___x_365_;
v___y_352_ = v___x_367_;
goto v___jp_349_;
}
}
}
}
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
lean_del_object(v___x_312_);
v___x_377_ = lean_nat_add(v___x_317_, v_size_318_);
v___x_378_ = lean_nat_add(v___x_377_, v_size_319_);
lean_dec(v_size_319_);
v___x_379_ = lean_nat_add(v___x_377_, v_size_335_);
lean_dec(v___x_377_);
lean_inc_ref(v_l_309_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 4, v_l_322_);
lean_ctor_set(v___x_333_, 3, v_l_309_);
lean_ctor_set(v___x_333_, 2, v_v_308_);
lean_ctor_set(v___x_333_, 1, v_k_307_);
lean_ctor_set(v___x_333_, 0, v___x_379_);
v___x_381_ = v___x_333_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_379_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_394_, 3, v_l_309_);
lean_ctor_set(v_reuseFailAlloc_394_, 4, v_l_322_);
v___x_381_ = v_reuseFailAlloc_394_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_388_; 
v_isSharedCheck_388_ = !lean_is_exclusive(v_l_309_);
if (v_isSharedCheck_388_ == 0)
{
lean_object* v_unused_389_; lean_object* v_unused_390_; lean_object* v_unused_391_; lean_object* v_unused_392_; lean_object* v_unused_393_; 
v_unused_389_ = lean_ctor_get(v_l_309_, 4);
lean_dec(v_unused_389_);
v_unused_390_ = lean_ctor_get(v_l_309_, 3);
lean_dec(v_unused_390_);
v_unused_391_ = lean_ctor_get(v_l_309_, 2);
lean_dec(v_unused_391_);
v_unused_392_ = lean_ctor_get(v_l_309_, 1);
lean_dec(v_unused_392_);
v_unused_393_ = lean_ctor_get(v_l_309_, 0);
lean_dec(v_unused_393_);
v___x_383_ = v_l_309_;
v_isShared_384_ = v_isSharedCheck_388_;
goto v_resetjp_382_;
}
else
{
lean_dec(v_l_309_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_388_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_386_; 
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 4, v_r_323_);
lean_ctor_set(v___x_383_, 3, v___x_381_);
lean_ctor_set(v___x_383_, 2, v_v_321_);
lean_ctor_set(v___x_383_, 1, v_k_320_);
lean_ctor_set(v___x_383_, 0, v___x_378_);
v___x_386_ = v___x_383_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v___x_378_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_k_320_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v_v_321_);
lean_ctor_set(v_reuseFailAlloc_387_, 3, v___x_381_);
lean_ctor_set(v_reuseFailAlloc_387_, 4, v_r_323_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_401_; 
v_l_401_ = lean_ctor_get(v_impl_316_, 3);
lean_inc(v_l_401_);
if (!lean_is_scalar(v_l_401_))
{
lean_object* v_r_402_; lean_object* v_k_403_; lean_object* v_v_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_427_; 
v_r_402_ = lean_ctor_get(v_impl_316_, 4);
v_k_403_ = lean_ctor_get(v_impl_316_, 1);
v_v_404_ = lean_ctor_get(v_impl_316_, 2);
v_isSharedCheck_427_ = !lean_is_exclusive(v_impl_316_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; lean_object* v_unused_429_; 
v_unused_428_ = lean_ctor_get(v_impl_316_, 3);
lean_dec(v_unused_428_);
v_unused_429_ = lean_ctor_get(v_impl_316_, 0);
lean_dec(v_unused_429_);
v___x_406_ = v_impl_316_;
v_isShared_407_ = v_isSharedCheck_427_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_r_402_);
lean_inc(v_v_404_);
lean_inc(v_k_403_);
lean_dec(v_impl_316_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_427_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v_k_408_; lean_object* v_v_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_423_; 
v_k_408_ = lean_ctor_get(v_l_401_, 1);
v_v_409_ = lean_ctor_get(v_l_401_, 2);
v_isSharedCheck_423_ = !lean_is_exclusive(v_l_401_);
if (v_isSharedCheck_423_ == 0)
{
lean_object* v_unused_424_; lean_object* v_unused_425_; lean_object* v_unused_426_; 
v_unused_424_ = lean_ctor_get(v_l_401_, 4);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v_l_401_, 3);
lean_dec(v_unused_425_);
v_unused_426_ = lean_ctor_get(v_l_401_, 0);
lean_dec(v_unused_426_);
v___x_411_ = v_l_401_;
v_isShared_412_ = v_isSharedCheck_423_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_v_409_);
lean_inc(v_k_408_);
lean_dec(v_l_401_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_423_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_413_; lean_object* v___x_415_; 
v___x_413_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_402_, 2);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 4, v_r_402_);
lean_ctor_set(v___x_411_, 3, v_r_402_);
lean_ctor_set(v___x_411_, 2, v_v_308_);
lean_ctor_set(v___x_411_, 1, v_k_307_);
lean_ctor_set(v___x_411_, 0, v___x_317_);
v___x_415_ = v___x_411_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_422_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_422_, 3, v_r_402_);
lean_ctor_set(v_reuseFailAlloc_422_, 4, v_r_402_);
v___x_415_ = v_reuseFailAlloc_422_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_417_; 
lean_inc(v_r_402_);
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 3, v_r_402_);
lean_ctor_set(v___x_406_, 0, v___x_317_);
v___x_417_ = v___x_406_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v_k_403_);
lean_ctor_set(v_reuseFailAlloc_421_, 2, v_v_404_);
lean_ctor_set(v_reuseFailAlloc_421_, 3, v_r_402_);
lean_ctor_set(v_reuseFailAlloc_421_, 4, v_r_402_);
v___x_417_ = v_reuseFailAlloc_421_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_419_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v___x_417_);
lean_ctor_set(v___x_312_, 3, v___x_415_);
lean_ctor_set(v___x_312_, 2, v_v_409_);
lean_ctor_set(v___x_312_, 1, v_k_408_);
lean_ctor_set(v___x_312_, 0, v___x_413_);
v___x_419_ = v___x_312_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_k_408_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_v_409_);
lean_ctor_set(v_reuseFailAlloc_420_, 3, v___x_415_);
lean_ctor_set(v_reuseFailAlloc_420_, 4, v___x_417_);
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
}
}
else
{
lean_object* v_r_430_; 
v_r_430_ = lean_ctor_get(v_impl_316_, 4);
lean_inc(v_r_430_);
if (!lean_is_scalar(v_r_430_))
{
lean_object* v_k_431_; lean_object* v_v_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_443_; 
v_k_431_ = lean_ctor_get(v_impl_316_, 1);
v_v_432_ = lean_ctor_get(v_impl_316_, 2);
v_isSharedCheck_443_ = !lean_is_exclusive(v_impl_316_);
if (v_isSharedCheck_443_ == 0)
{
lean_object* v_unused_444_; lean_object* v_unused_445_; lean_object* v_unused_446_; 
v_unused_444_ = lean_ctor_get(v_impl_316_, 4);
lean_dec(v_unused_444_);
v_unused_445_ = lean_ctor_get(v_impl_316_, 3);
lean_dec(v_unused_445_);
v_unused_446_ = lean_ctor_get(v_impl_316_, 0);
lean_dec(v_unused_446_);
v___x_434_ = v_impl_316_;
v_isShared_435_ = v_isSharedCheck_443_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_v_432_);
lean_inc(v_k_431_);
lean_dec(v_impl_316_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_443_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_436_; lean_object* v___x_438_; 
v___x_436_ = lean_unsigned_to_nat(3u);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 4, v_l_401_);
lean_ctor_set(v___x_434_, 2, v_v_308_);
lean_ctor_set(v___x_434_, 1, v_k_307_);
lean_ctor_set(v___x_434_, 0, v___x_317_);
v___x_438_ = v___x_434_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_442_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_442_, 3, v_l_401_);
lean_ctor_set(v_reuseFailAlloc_442_, 4, v_l_401_);
v___x_438_ = v_reuseFailAlloc_442_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
lean_object* v___x_440_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_r_430_);
lean_ctor_set(v___x_312_, 3, v___x_438_);
lean_ctor_set(v___x_312_, 2, v_v_432_);
lean_ctor_set(v___x_312_, 1, v_k_431_);
lean_ctor_set(v___x_312_, 0, v___x_436_);
v___x_440_ = v___x_312_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_436_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v_k_431_);
lean_ctor_set(v_reuseFailAlloc_441_, 2, v_v_432_);
lean_ctor_set(v_reuseFailAlloc_441_, 3, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_441_, 4, v_r_430_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
else
{
lean_object* v___x_447_; lean_object* v___x_449_; 
v___x_447_ = lean_unsigned_to_nat(2u);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_impl_316_);
lean_ctor_set(v___x_312_, 3, v_r_430_);
lean_ctor_set(v___x_312_, 0, v___x_447_);
v___x_449_ = v___x_312_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v___x_447_);
lean_ctor_set(v_reuseFailAlloc_450_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_450_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_450_, 3, v_r_430_);
lean_ctor_set(v_reuseFailAlloc_450_, 4, v_impl_316_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
return v___x_449_;
}
}
}
}
}
else
{
lean_object* v___x_452_; 
lean_dec(v_v_308_);
lean_dec(v_k_307_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 2, v_v_304_);
lean_ctor_set(v___x_312_, 1, v_k_303_);
v___x_452_ = v___x_312_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_size_306_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_k_303_);
lean_ctor_set(v_reuseFailAlloc_453_, 2, v_v_304_);
lean_ctor_set(v_reuseFailAlloc_453_, 3, v_l_309_);
lean_ctor_set(v_reuseFailAlloc_453_, 4, v_r_310_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
else
{
lean_object* v_impl_454_; lean_object* v___x_455_; 
lean_dec(v_size_306_);
v_impl_454_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_k_303_, v_v_304_, v_l_309_);
v___x_455_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_310_))
{
lean_object* v_size_456_; lean_object* v_size_457_; lean_object* v_k_458_; lean_object* v_v_459_; lean_object* v_l_460_; lean_object* v_r_461_; lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; 
v_size_456_ = lean_ctor_get(v_r_310_, 0);
v_size_457_ = lean_ctor_get(v_impl_454_, 0);
v_k_458_ = lean_ctor_get(v_impl_454_, 1);
v_v_459_ = lean_ctor_get(v_impl_454_, 2);
v_l_460_ = lean_ctor_get(v_impl_454_, 3);
v_r_461_ = lean_ctor_get(v_impl_454_, 4);
lean_inc(v_r_461_);
v___x_462_ = lean_unsigned_to_nat(3u);
v___x_463_ = lean_nat_mul(v___x_462_, v_size_456_);
v___x_464_ = lean_nat_dec_lt(v___x_463_, v_size_457_);
lean_dec(v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_468_; 
lean_dec(v_r_461_);
v___x_465_ = lean_nat_add(v___x_455_, v_size_457_);
v___x_466_ = lean_nat_add(v___x_465_, v_size_456_);
lean_dec(v___x_465_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 3, v_impl_454_);
lean_ctor_set(v___x_312_, 0, v___x_466_);
v___x_468_ = v___x_312_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_469_, 3, v_impl_454_);
lean_ctor_set(v_reuseFailAlloc_469_, 4, v_r_310_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
else
{
lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_535_; 
lean_inc(v_l_460_);
lean_inc(v_v_459_);
lean_inc(v_k_458_);
lean_inc(v_size_457_);
v_isSharedCheck_535_ = !lean_is_exclusive(v_impl_454_);
if (v_isSharedCheck_535_ == 0)
{
lean_object* v_unused_536_; lean_object* v_unused_537_; lean_object* v_unused_538_; lean_object* v_unused_539_; lean_object* v_unused_540_; 
v_unused_536_ = lean_ctor_get(v_impl_454_, 4);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_impl_454_, 3);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_impl_454_, 2);
lean_dec(v_unused_538_);
v_unused_539_ = lean_ctor_get(v_impl_454_, 1);
lean_dec(v_unused_539_);
v_unused_540_ = lean_ctor_get(v_impl_454_, 0);
lean_dec(v_unused_540_);
v___x_471_ = v_impl_454_;
v_isShared_472_ = v_isSharedCheck_535_;
goto v_resetjp_470_;
}
else
{
lean_dec(v_impl_454_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_535_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v_size_473_; lean_object* v_size_474_; lean_object* v_k_475_; lean_object* v_v_476_; lean_object* v_l_477_; lean_object* v_r_478_; lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_size_473_ = lean_ctor_get(v_l_460_, 0);
v_size_474_ = lean_ctor_get(v_r_461_, 0);
v_k_475_ = lean_ctor_get(v_r_461_, 1);
v_v_476_ = lean_ctor_get(v_r_461_, 2);
v_l_477_ = lean_ctor_get(v_r_461_, 3);
v_r_478_ = lean_ctor_get(v_r_461_, 4);
v___x_479_ = lean_unsigned_to_nat(2u);
v___x_480_ = lean_nat_mul(v___x_479_, v_size_473_);
v___x_481_ = lean_nat_dec_lt(v_size_474_, v___x_480_);
lean_dec(v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_510_; 
lean_inc(v_r_478_);
lean_inc(v_l_477_);
lean_inc(v_v_476_);
lean_inc(v_k_475_);
v_isSharedCheck_510_ = !lean_is_exclusive(v_r_461_);
if (v_isSharedCheck_510_ == 0)
{
lean_object* v_unused_511_; lean_object* v_unused_512_; lean_object* v_unused_513_; lean_object* v_unused_514_; lean_object* v_unused_515_; 
v_unused_511_ = lean_ctor_get(v_r_461_, 4);
lean_dec(v_unused_511_);
v_unused_512_ = lean_ctor_get(v_r_461_, 3);
lean_dec(v_unused_512_);
v_unused_513_ = lean_ctor_get(v_r_461_, 2);
lean_dec(v_unused_513_);
v_unused_514_ = lean_ctor_get(v_r_461_, 1);
lean_dec(v_unused_514_);
v_unused_515_ = lean_ctor_get(v_r_461_, 0);
lean_dec(v_unused_515_);
v___x_483_ = v_r_461_;
v_isShared_484_ = v_isSharedCheck_510_;
goto v_resetjp_482_;
}
else
{
lean_dec(v_r_461_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_510_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___x_498_; lean_object* v___y_500_; 
v___x_485_ = lean_nat_add(v___x_455_, v_size_457_);
lean_dec(v_size_457_);
v___x_486_ = lean_nat_add(v___x_485_, v_size_456_);
lean_dec(v___x_485_);
v___x_498_ = lean_nat_add(v___x_455_, v_size_473_);
if (!lean_is_scalar(v_l_477_))
{
lean_object* v_size_508_; 
v_size_508_ = lean_ctor_get(v_l_477_, 0);
lean_inc(v_size_508_);
v___y_500_ = v_size_508_;
goto v___jp_499_;
}
else
{
lean_object* v___x_509_; 
v___x_509_ = lean_unsigned_to_nat(0u);
v___y_500_ = v___x_509_;
goto v___jp_499_;
}
v___jp_487_:
{
lean_object* v___x_491_; lean_object* v___x_493_; 
v___x_491_ = lean_nat_add(v___y_489_, v___y_490_);
lean_dec(v___y_490_);
lean_dec(v___y_489_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 4, v_r_310_);
lean_ctor_set(v___x_483_, 3, v_r_478_);
lean_ctor_set(v___x_483_, 2, v_v_308_);
lean_ctor_set(v___x_483_, 1, v_k_307_);
lean_ctor_set(v___x_483_, 0, v___x_491_);
v___x_493_ = v___x_483_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v_r_478_);
lean_ctor_set(v_reuseFailAlloc_497_, 4, v_r_310_);
v___x_493_ = v_reuseFailAlloc_497_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
lean_object* v___x_495_; 
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v___x_493_);
lean_ctor_set(v___x_471_, 3, v___y_488_);
lean_ctor_set(v___x_471_, 2, v_v_476_);
lean_ctor_set(v___x_471_, 1, v_k_475_);
lean_ctor_set(v___x_471_, 0, v___x_486_);
v___x_495_ = v___x_471_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v___x_486_);
lean_ctor_set(v_reuseFailAlloc_496_, 1, v_k_475_);
lean_ctor_set(v_reuseFailAlloc_496_, 2, v_v_476_);
lean_ctor_set(v_reuseFailAlloc_496_, 3, v___y_488_);
lean_ctor_set(v_reuseFailAlloc_496_, 4, v___x_493_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
}
v___jp_499_:
{
lean_object* v___x_501_; lean_object* v___x_503_; 
v___x_501_ = lean_nat_add(v___x_498_, v___y_500_);
lean_dec(v___y_500_);
lean_dec(v___x_498_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_l_477_);
lean_ctor_set(v___x_312_, 3, v_l_460_);
lean_ctor_set(v___x_312_, 2, v_v_459_);
lean_ctor_set(v___x_312_, 1, v_k_458_);
lean_ctor_set(v___x_312_, 0, v___x_501_);
v___x_503_ = v___x_312_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v___x_501_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_k_458_);
lean_ctor_set(v_reuseFailAlloc_507_, 2, v_v_459_);
lean_ctor_set(v_reuseFailAlloc_507_, 3, v_l_460_);
lean_ctor_set(v_reuseFailAlloc_507_, 4, v_l_477_);
v___x_503_ = v_reuseFailAlloc_507_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; 
v___x_504_ = lean_nat_add(v___x_455_, v_size_456_);
if (!lean_is_scalar(v_r_478_))
{
lean_object* v_size_505_; 
v_size_505_ = lean_ctor_get(v_r_478_, 0);
lean_inc(v_size_505_);
v___y_488_ = v___x_503_;
v___y_489_ = v___x_504_;
v___y_490_ = v_size_505_;
goto v___jp_487_;
}
else
{
lean_object* v___x_506_; 
v___x_506_ = lean_unsigned_to_nat(0u);
v___y_488_ = v___x_503_;
v___y_489_ = v___x_504_;
v___y_490_ = v___x_506_;
goto v___jp_487_;
}
}
}
}
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_521_; 
lean_del_object(v___x_312_);
v___x_516_ = lean_nat_add(v___x_455_, v_size_457_);
lean_dec(v_size_457_);
v___x_517_ = lean_nat_add(v___x_516_, v_size_456_);
lean_dec(v___x_516_);
v___x_518_ = lean_nat_add(v___x_455_, v_size_456_);
v___x_519_ = lean_nat_add(v___x_518_, v_size_474_);
lean_dec(v___x_518_);
lean_inc_ref(v_r_310_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 4, v_r_310_);
lean_ctor_set(v___x_471_, 3, v_r_461_);
lean_ctor_set(v___x_471_, 2, v_v_308_);
lean_ctor_set(v___x_471_, 1, v_k_307_);
lean_ctor_set(v___x_471_, 0, v___x_519_);
v___x_521_ = v___x_471_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_519_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v_r_461_);
lean_ctor_set(v_reuseFailAlloc_534_, 4, v_r_310_);
v___x_521_ = v_reuseFailAlloc_534_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_528_; 
v_isSharedCheck_528_ = !lean_is_exclusive(v_r_310_);
if (v_isSharedCheck_528_ == 0)
{
lean_object* v_unused_529_; lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; lean_object* v_unused_533_; 
v_unused_529_ = lean_ctor_get(v_r_310_, 4);
lean_dec(v_unused_529_);
v_unused_530_ = lean_ctor_get(v_r_310_, 3);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_r_310_, 2);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_r_310_, 1);
lean_dec(v_unused_532_);
v_unused_533_ = lean_ctor_get(v_r_310_, 0);
lean_dec(v_unused_533_);
v___x_523_ = v_r_310_;
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
else
{
lean_dec(v_r_310_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_526_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 4, v___x_521_);
lean_ctor_set(v___x_523_, 3, v_l_460_);
lean_ctor_set(v___x_523_, 2, v_v_459_);
lean_ctor_set(v___x_523_, 1, v_k_458_);
lean_ctor_set(v___x_523_, 0, v___x_517_);
v___x_526_ = v___x_523_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_517_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_k_458_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_v_459_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_l_460_);
lean_ctor_set(v_reuseFailAlloc_527_, 4, v___x_521_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_541_; 
v_l_541_ = lean_ctor_get(v_impl_454_, 3);
if (!lean_is_scalar(v_l_541_))
{
lean_object* v_r_542_; lean_object* v_k_543_; lean_object* v_v_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_555_; 
lean_inc_ref(v_l_541_);
v_r_542_ = lean_ctor_get(v_impl_454_, 4);
v_k_543_ = lean_ctor_get(v_impl_454_, 1);
v_v_544_ = lean_ctor_get(v_impl_454_, 2);
v_isSharedCheck_555_ = !lean_is_exclusive(v_impl_454_);
if (v_isSharedCheck_555_ == 0)
{
lean_object* v_unused_556_; lean_object* v_unused_557_; 
v_unused_556_ = lean_ctor_get(v_impl_454_, 3);
lean_dec(v_unused_556_);
v_unused_557_ = lean_ctor_get(v_impl_454_, 0);
lean_dec(v_unused_557_);
v___x_546_ = v_impl_454_;
v_isShared_547_ = v_isSharedCheck_555_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_r_542_);
lean_inc(v_v_544_);
lean_inc(v_k_543_);
lean_dec(v_impl_454_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_555_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_542_);
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 3, v_r_542_);
lean_ctor_set(v___x_546_, 2, v_v_308_);
lean_ctor_set(v___x_546_, 1, v_k_307_);
lean_ctor_set(v___x_546_, 0, v___x_455_);
v___x_550_ = v___x_546_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_554_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_554_, 3, v_r_542_);
lean_ctor_set(v_reuseFailAlloc_554_, 4, v_r_542_);
v___x_550_ = v_reuseFailAlloc_554_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_552_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v___x_550_);
lean_ctor_set(v___x_312_, 3, v_l_541_);
lean_ctor_set(v___x_312_, 2, v_v_544_);
lean_ctor_set(v___x_312_, 1, v_k_543_);
lean_ctor_set(v___x_312_, 0, v___x_548_);
v___x_552_ = v___x_312_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_k_543_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v_v_544_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_l_541_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v___x_550_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
}
else
{
lean_object* v_r_558_; 
v_r_558_ = lean_ctor_get(v_impl_454_, 4);
lean_inc(v_r_558_);
if (!lean_is_scalar(v_r_558_))
{
lean_object* v_k_559_; lean_object* v_v_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_583_; 
lean_inc(v_l_541_);
v_k_559_ = lean_ctor_get(v_impl_454_, 1);
v_v_560_ = lean_ctor_get(v_impl_454_, 2);
v_isSharedCheck_583_ = !lean_is_exclusive(v_impl_454_);
if (v_isSharedCheck_583_ == 0)
{
lean_object* v_unused_584_; lean_object* v_unused_585_; lean_object* v_unused_586_; 
v_unused_584_ = lean_ctor_get(v_impl_454_, 4);
lean_dec(v_unused_584_);
v_unused_585_ = lean_ctor_get(v_impl_454_, 3);
lean_dec(v_unused_585_);
v_unused_586_ = lean_ctor_get(v_impl_454_, 0);
lean_dec(v_unused_586_);
v___x_562_ = v_impl_454_;
v_isShared_563_ = v_isSharedCheck_583_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_v_560_);
lean_inc(v_k_559_);
lean_dec(v_impl_454_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_583_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v_k_564_; lean_object* v_v_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_579_; 
v_k_564_ = lean_ctor_get(v_r_558_, 1);
v_v_565_ = lean_ctor_get(v_r_558_, 2);
v_isSharedCheck_579_ = !lean_is_exclusive(v_r_558_);
if (v_isSharedCheck_579_ == 0)
{
lean_object* v_unused_580_; lean_object* v_unused_581_; lean_object* v_unused_582_; 
v_unused_580_ = lean_ctor_get(v_r_558_, 4);
lean_dec(v_unused_580_);
v_unused_581_ = lean_ctor_get(v_r_558_, 3);
lean_dec(v_unused_581_);
v_unused_582_ = lean_ctor_get(v_r_558_, 0);
lean_dec(v_unused_582_);
v___x_567_ = v_r_558_;
v_isShared_568_ = v_isSharedCheck_579_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_v_565_);
lean_inc(v_k_564_);
lean_dec(v_r_558_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_579_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v___x_571_; 
v___x_569_ = lean_unsigned_to_nat(3u);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 4, v_l_541_);
lean_ctor_set(v___x_567_, 3, v_l_541_);
lean_ctor_set(v___x_567_, 2, v_v_560_);
lean_ctor_set(v___x_567_, 1, v_k_559_);
lean_ctor_set(v___x_567_, 0, v___x_455_);
v___x_571_ = v___x_567_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_578_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_578_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_578_, 3, v_l_541_);
lean_ctor_set(v_reuseFailAlloc_578_, 4, v_l_541_);
v___x_571_ = v_reuseFailAlloc_578_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_573_; 
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 4, v_l_541_);
lean_ctor_set(v___x_562_, 2, v_v_308_);
lean_ctor_set(v___x_562_, 1, v_k_307_);
lean_ctor_set(v___x_562_, 0, v___x_455_);
v___x_573_ = v___x_562_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_577_, 3, v_l_541_);
lean_ctor_set(v_reuseFailAlloc_577_, 4, v_l_541_);
v___x_573_ = v_reuseFailAlloc_577_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_575_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v___x_573_);
lean_ctor_set(v___x_312_, 3, v___x_571_);
lean_ctor_set(v___x_312_, 2, v_v_565_);
lean_ctor_set(v___x_312_, 1, v_k_564_);
lean_ctor_set(v___x_312_, 0, v___x_569_);
v___x_575_ = v___x_312_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_k_564_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_v_565_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v___x_571_);
lean_ctor_set(v_reuseFailAlloc_576_, 4, v___x_573_);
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
}
}
else
{
lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_587_ = lean_unsigned_to_nat(2u);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_r_558_);
lean_ctor_set(v___x_312_, 3, v_impl_454_);
lean_ctor_set(v___x_312_, 0, v___x_587_);
v___x_589_ = v___x_312_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_590_, 3, v_impl_454_);
lean_ctor_set(v_reuseFailAlloc_590_, 4, v_r_558_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = lean_unsigned_to_nat(1u);
v___x_593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
lean_ctor_set(v___x_593_, 1, v_k_303_);
lean_ctor_set(v___x_593_, 2, v_v_304_);
lean_ctor_set(v___x_593_, 3, v_t_305_);
lean_ctor_set(v___x_593_, 4, v_t_305_);
return v___x_593_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(lean_object* v_p_594_, uint8_t v_d_595_, lean_object* v_00_u03b4_596_){
_start:
{
lean_object* v_changesBefore_597_; lean_object* v_changesAfter_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_607_; 
v_changesBefore_597_ = lean_ctor_get(v_00_u03b4_596_, 0);
v_changesAfter_598_ = lean_ctor_get(v_00_u03b4_596_, 1);
v_isSharedCheck_607_ = !lean_is_exclusive(v_00_u03b4_596_);
if (v_isSharedCheck_607_ == 0)
{
v___x_600_ = v_00_u03b4_596_;
v_isShared_601_ = v_isSharedCheck_607_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_changesAfter_598_);
lean_inc(v_changesBefore_597_);
lean_dec(v_00_u03b4_596_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_607_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_605_; 
v___x_602_ = lean_box(v_d_595_);
v___x_603_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_p_594_, v___x_602_, v_changesBefore_597_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 0, v___x_603_);
v___x_605_ = v___x_600_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_changesAfter_598_);
v___x_605_ = v_reuseFailAlloc_606_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
return v___x_605_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange___boxed(lean_object* v_p_608_, lean_object* v_d_609_, lean_object* v_00_u03b4_610_){
_start:
{
uint8_t v_d_boxed_611_; lean_object* v_res_612_; 
v_d_boxed_611_ = lean_unbox(v_d_609_);
v_res_612_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(v_p_608_, v_d_boxed_611_, v_00_u03b4_610_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0(lean_object* v_00_u03b2_613_, lean_object* v_k_614_, lean_object* v_v_615_, lean_object* v_t_616_, lean_object* v_hl_617_){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_k_614_, v_v_615_, v_t_616_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange(lean_object* v_p_619_, uint8_t v_d_620_, lean_object* v_00_u03b4_621_){
_start:
{
lean_object* v_changesBefore_622_; lean_object* v_changesAfter_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_632_; 
v_changesBefore_622_ = lean_ctor_get(v_00_u03b4_621_, 0);
v_changesAfter_623_ = lean_ctor_get(v_00_u03b4_621_, 1);
v_isSharedCheck_632_ = !lean_is_exclusive(v_00_u03b4_621_);
if (v_isSharedCheck_632_ == 0)
{
v___x_625_ = v_00_u03b4_621_;
v_isShared_626_ = v_isSharedCheck_632_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_changesAfter_623_);
lean_inc(v_changesBefore_622_);
lean_dec(v_00_u03b4_621_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_632_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_627_ = lean_box(v_d_620_);
v___x_628_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_p_619_, v___x_627_, v_changesAfter_623_);
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 1, v___x_628_);
v___x_630_ = v___x_625_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_changesBefore_622_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v___x_628_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange___boxed(lean_object* v_p_633_, lean_object* v_d_634_, lean_object* v_00_u03b4_635_){
_start:
{
uint8_t v_d_boxed_636_; lean_object* v_res_637_; 
v_d_boxed_636_ = lean_unbox(v_d_634_);
v_res_637_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertAfterChange(v_p_633_, v_d_boxed_636_, v_00_u03b4_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(lean_object* v_before_638_, lean_object* v_after_639_, uint8_t v_d_640_){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_641_ = lean_box(1);
v___x_642_ = lean_box(v_d_640_);
v___x_643_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_before_638_, v___x_642_, v___x_641_);
v___x_644_ = lean_box(v_d_640_);
v___x_645_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange_spec__0___redArg(v_after_639_, v___x_644_, v___x_641_);
v___x_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_643_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos___boxed(lean_object* v_before_647_, lean_object* v_after_648_, lean_object* v_d_649_){
_start:
{
uint8_t v_d_boxed_650_; lean_object* v_res_651_; 
v_d_boxed_650_ = lean_unbox(v_d_649_);
v_res_651_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v_before_647_, v_after_648_, v_d_boxed_650_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(lean_object* v_before_652_, lean_object* v_after_653_, uint8_t v_d_654_){
_start:
{
lean_object* v_pos_655_; lean_object* v_pos_656_; lean_object* v___x_657_; 
v_pos_655_ = lean_ctor_get(v_before_652_, 1);
lean_inc(v_pos_655_);
lean_dec_ref(v_before_652_);
v_pos_656_ = lean_ctor_get(v_after_653_, 1);
lean_inc(v_pos_656_);
lean_dec_ref(v_after_653_);
v___x_657_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v_pos_655_, v_pos_656_, v_d_654_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange___boxed(lean_object* v_before_658_, lean_object* v_after_659_, lean_object* v_d_660_){
_start:
{
uint8_t v_d_boxed_661_; lean_object* v_res_662_; 
v_d_boxed_661_ = lean_unbox(v_d_660_);
v_res_662_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_658_, v_after_659_, v_d_boxed_661_);
return v_res_662_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(lean_object* v_d_663_){
_start:
{
lean_object* v_changesAfter_664_; 
v_changesAfter_664_ = lean_ctor_get(v_d_663_, 1);
if (!lean_is_scalar(v_changesAfter_664_))
{
uint8_t v___x_665_; 
v___x_665_ = 0;
return v___x_665_;
}
else
{
lean_object* v_changesBefore_666_; 
v_changesBefore_666_ = lean_ctor_get(v_d_663_, 0);
if (!lean_is_scalar(v_changesBefore_666_))
{
uint8_t v___x_667_; 
v___x_667_ = 0;
return v___x_667_;
}
else
{
uint8_t v___x_668_; 
v___x_668_ = 1;
return v___x_668_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty___boxed(lean_object* v_d_669_){
_start:
{
uint8_t v_res_670_; lean_object* v_r_671_; 
v_res_670_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(v_d_669_);
lean_dec_ref(v_d_669_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0(lean_object* v_k_672_, lean_object* v_b_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v___x_679_; 
lean_inc(v___y_677_);
lean_inc_ref(v___y_676_);
lean_inc(v___y_675_);
lean_inc_ref(v___y_674_);
v___x_679_ = lean_apply_6(v_k_672_, v_b_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, lean_box(0));
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0___boxed(lean_object* v_k_680_, lean_object* v_b_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0(v_k_680_, v_b_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(lean_object* v_name_688_, uint8_t v_bi_689_, lean_object* v_type_690_, lean_object* v_k_691_, uint8_t v_kind_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
lean_object* v___f_698_; lean_object* v___x_699_; 
v___f_698_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_698_, 0, v_k_691_);
v___x_699_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_688_, v_bi_689_, v_type_690_, v___f_698_, v_kind_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
if (lean_ptr_tag(v___x_699_) == 0)
{
lean_object* v_a_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_707_; 
v_a_700_ = lean_ctor_get(v___x_699_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_707_ == 0)
{
v___x_702_ = v___x_699_;
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_a_700_);
lean_dec(v___x_699_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_705_; 
if (v_isShared_703_ == 0)
{
v___x_705_ = v___x_702_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_a_700_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
else
{
lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_715_; 
v_a_708_ = lean_ctor_get(v___x_699_, 0);
v_isSharedCheck_715_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_715_ == 0)
{
v___x_710_ = v___x_699_;
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_dec(v___x_699_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_713_; 
if (v_isShared_711_ == 0)
{
v___x_713_ = v___x_710_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_a_708_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg___boxed(lean_object* v_name_716_, lean_object* v_bi_717_, lean_object* v_type_718_, lean_object* v_k_719_, lean_object* v_kind_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
uint8_t v_bi_boxed_726_; uint8_t v_kind_boxed_727_; lean_object* v_res_728_; 
v_bi_boxed_726_ = lean_unbox(v_bi_717_);
v_kind_boxed_727_ = lean_unbox(v_kind_720_);
v_res_728_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(v_name_716_, v_bi_boxed_726_, v_type_718_, v_k_719_, v_kind_boxed_727_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6(lean_object* v_00_u03b1_729_, lean_object* v_name_730_, uint8_t v_bi_731_, lean_object* v_type_732_, lean_object* v_k_733_, uint8_t v_kind_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(v_name_730_, v_bi_731_, v_type_732_, v_k_733_, v_kind_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___boxed(lean_object* v_00_u03b1_741_, lean_object* v_name_742_, lean_object* v_bi_743_, lean_object* v_type_744_, lean_object* v_k_745_, lean_object* v_kind_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
uint8_t v_bi_boxed_752_; uint8_t v_kind_boxed_753_; lean_object* v_res_754_; 
v_bi_boxed_752_ = lean_unbox(v_bi_743_);
v_kind_boxed_753_ = lean_unbox(v_kind_746_);
v_res_754_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6(v_00_u03b1_741_, v_name_742_, v_bi_boxed_752_, v_type_744_, v_k_745_, v_kind_boxed_753_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v___y_748_);
lean_dec_ref(v___y_747_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(uint8_t v_b_u2082_755_, lean_object* v_k_756_, lean_object* v_t_757_){
_start:
{
if (!lean_is_scalar(v_t_757_))
{
lean_object* v_size_758_; lean_object* v_k_759_; lean_object* v_v_760_; lean_object* v_l_761_; lean_object* v_r_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_776_; 
v_size_758_ = lean_ctor_get(v_t_757_, 0);
v_k_759_ = lean_ctor_get(v_t_757_, 1);
v_v_760_ = lean_ctor_get(v_t_757_, 2);
v_l_761_ = lean_ctor_get(v_t_757_, 3);
v_r_762_ = lean_ctor_get(v_t_757_, 4);
v_isSharedCheck_776_ = !lean_is_exclusive(v_t_757_);
if (v_isSharedCheck_776_ == 0)
{
v___x_764_ = v_t_757_;
v_isShared_765_ = v_isSharedCheck_776_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_r_762_);
lean_inc(v_l_761_);
lean_inc(v_v_760_);
lean_inc(v_k_759_);
lean_inc(v_size_758_);
lean_dec(v_t_757_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_776_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
uint8_t v___x_766_; 
v___x_766_ = lean_nat_dec_lt(v_k_756_, v_k_759_);
if (v___x_766_ == 0)
{
uint8_t v___x_767_; 
v___x_767_ = lean_nat_dec_eq(v_k_756_, v_k_759_);
if (v___x_767_ == 0)
{
lean_object* v_impl_768_; lean_object* v___x_769_; 
lean_del_object(v___x_764_);
lean_dec(v_size_758_);
v_impl_768_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_755_, v_k_756_, v_r_762_);
v___x_769_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_759_, v_v_760_, v_l_761_, v_impl_768_);
return v___x_769_;
}
else
{
lean_object* v___x_770_; lean_object* v___x_772_; 
lean_dec(v_v_760_);
lean_dec(v_k_759_);
v___x_770_ = lean_box(v_b_u2082_755_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 2, v___x_770_);
lean_ctor_set(v___x_764_, 1, v_k_756_);
v___x_772_ = v___x_764_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_size_758_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_k_756_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v___x_770_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v_l_761_);
lean_ctor_set(v_reuseFailAlloc_773_, 4, v_r_762_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
else
{
lean_object* v_impl_774_; lean_object* v___x_775_; 
lean_del_object(v___x_764_);
lean_dec(v_size_758_);
v_impl_774_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_755_, v_k_756_, v_l_761_);
v___x_775_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_759_, v_v_760_, v_impl_774_, v_r_762_);
return v___x_775_;
}
}
}
else
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_777_ = lean_unsigned_to_nat(1u);
v___x_778_ = lean_box(v_b_u2082_755_);
v___x_779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v_k_756_);
lean_ctor_set(v___x_779_, 2, v___x_778_);
lean_ctor_set(v___x_779_, 3, v_t_757_);
lean_ctor_set(v___x_779_, 4, v_t_757_);
return v___x_779_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg___boxed(lean_object* v_b_u2082_780_, lean_object* v_k_781_, lean_object* v_t_782_){
_start:
{
uint8_t v_b_u2082_boxed_783_; lean_object* v_res_784_; 
v_b_u2082_boxed_783_ = lean_unbox(v_b_u2082_780_);
v_res_784_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_boxed_783_, v_k_781_, v_t_782_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(lean_object* v_init_785_, lean_object* v_x_786_){
_start:
{
if (!lean_is_scalar(v_x_786_))
{
lean_object* v_k_787_; lean_object* v_v_788_; lean_object* v_l_789_; lean_object* v_r_790_; lean_object* v___x_791_; uint8_t v___x_792_; lean_object* v___x_793_; 
v_k_787_ = lean_ctor_get(v_x_786_, 1);
lean_inc(v_k_787_);
v_v_788_ = lean_ctor_get(v_x_786_, 2);
lean_inc(v_v_788_);
v_l_789_ = lean_ctor_get(v_x_786_, 3);
lean_inc(v_l_789_);
v_r_790_ = lean_ctor_get(v_x_786_, 4);
lean_inc(v_r_790_);
lean_dec_ref_known(v_x_786_, 5);
v___x_791_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_init_785_, v_l_789_);
v___x_792_ = lean_unbox(v_v_788_);
lean_dec(v_v_788_);
v___x_793_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v___x_792_, v_k_787_, v___x_791_);
v_init_785_ = v___x_793_;
v_x_786_ = v_r_790_;
goto _start;
}
else
{
return v_init_785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(lean_object* v_as_795_, size_t v_i_796_, size_t v_stop_797_, lean_object* v_b_798_){
_start:
{
uint8_t v___x_799_; 
v___x_799_ = lean_usize_dec_eq(v_i_796_, v_stop_797_);
if (v___x_799_ == 0)
{
lean_object* v_changesBefore_800_; lean_object* v_changesAfter_801_; lean_object* v___x_802_; lean_object* v_changesBefore_803_; lean_object* v_changesAfter_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_816_; 
v_changesBefore_800_ = lean_ctor_get(v_b_798_, 0);
lean_inc(v_changesBefore_800_);
v_changesAfter_801_ = lean_ctor_get(v_b_798_, 1);
lean_inc(v_changesAfter_801_);
lean_dec_ref(v_b_798_);
v___x_802_ = lean_array_uget(v_as_795_, v_i_796_);
v_changesBefore_803_ = lean_ctor_get(v___x_802_, 0);
v_changesAfter_804_ = lean_ctor_get(v___x_802_, 1);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_802_);
if (v_isSharedCheck_816_ == 0)
{
v___x_806_ = v___x_802_;
v_isShared_807_ = v_isSharedCheck_816_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_changesAfter_804_);
lean_inc(v_changesBefore_803_);
lean_dec(v___x_802_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_816_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_811_; 
v___x_808_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesBefore_800_, v_changesBefore_803_);
v___x_809_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesAfter_801_, v_changesAfter_804_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v___x_809_);
lean_ctor_set(v___x_806_, 0, v___x_808_);
v___x_811_ = v___x_806_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v___x_809_);
v___x_811_ = v_reuseFailAlloc_815_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
size_t v___x_812_; size_t v___x_813_; 
v___x_812_ = ((size_t)1ULL);
v___x_813_ = lean_usize_add(v_i_796_, v___x_812_);
v_i_796_ = v___x_813_;
v_b_798_ = v___x_811_;
goto _start;
}
}
}
else
{
return v_b_798_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9___boxed(lean_object* v_as_817_, lean_object* v_i_818_, lean_object* v_stop_819_, lean_object* v_b_820_){
_start:
{
size_t v_i_boxed_821_; size_t v_stop_boxed_822_; lean_object* v_res_823_; 
v_i_boxed_821_ = lean_unbox_usize(v_i_818_);
lean_dec(v_i_818_);
v_stop_boxed_822_ = lean_unbox_usize(v_stop_819_);
lean_dec(v_stop_819_);
v_res_823_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(v_as_817_, v_i_boxed_821_, v_stop_boxed_822_, v_b_820_);
lean_dec_ref(v_as_817_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(lean_object* v_msgData_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v___x_830_; lean_object* v_env_831_; uint8_t v___x_832_; lean_object* v_env_833_; lean_object* v___x_834_; lean_object* v_toCold_835_; lean_object* v_mctx_836_; lean_object* v_lctx_837_; lean_object* v_options_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_830_ = lean_st_ref_get(v___y_828_);
v_env_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc_ref(v_env_831_);
lean_dec(v___x_830_);
v___x_832_ = 0;
v_env_833_ = l_Lean_Environment_setRecordingDeps(v_env_831_, v___x_832_);
v___x_834_ = lean_st_ref_get(v___y_826_);
v_toCold_835_ = lean_ctor_get(v___y_827_, 0);
v_mctx_836_ = lean_ctor_get(v___x_834_, 0);
lean_inc_ref(v_mctx_836_);
lean_dec(v___x_834_);
v_lctx_837_ = lean_ctor_get(v___y_825_, 2);
v_options_838_ = lean_ctor_get(v_toCold_835_, 2);
lean_inc_ref(v_options_838_);
lean_inc_ref(v_lctx_837_);
v___x_839_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_839_, 0, v_env_833_);
lean_ctor_set(v___x_839_, 1, v_mctx_836_);
lean_ctor_set(v___x_839_, 2, v_lctx_837_);
lean_ctor_set(v___x_839_, 3, v_options_838_);
v___x_840_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
lean_ctor_set(v___x_840_, 1, v_msgData_824_);
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4___boxed(lean_object* v_msgData_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(v_msgData_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(lean_object* v_msg_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_){
_start:
{
lean_object* v_ref_855_; lean_object* v___x_856_; lean_object* v_a_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_865_; 
v_ref_855_ = lean_ctor_get(v___y_852_, 2);
v___x_856_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3_spec__4(v_msg_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v_a_857_ = lean_ctor_get(v___x_856_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_865_ == 0)
{
v___x_859_ = v___x_856_;
v_isShared_860_ = v_isSharedCheck_865_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_a_857_);
lean_dec(v___x_856_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_865_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_861_; lean_object* v___x_863_; 
lean_inc(v_ref_855_);
v___x_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_861_, 0, v_ref_855_);
lean_ctor_set(v___x_861_, 1, v_a_857_);
if (v_isShared_860_ == 0)
{
lean_ctor_set_tag(v___x_859_, 1);
lean_ctor_set(v___x_859_, 0, v___x_861_);
v___x_863_ = v___x_859_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg___boxed(lean_object* v_msg_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v_msg_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(lean_object* v_x_873_, lean_object* v_x_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
if (!lean_is_scalar(v_x_873_))
{
lean_object* v_head_882_; lean_object* v_tail_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_901_; 
v_head_882_ = lean_ctor_get(v_x_873_, 0);
v_tail_883_ = lean_ctor_get(v_x_873_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v_x_873_);
if (v_isSharedCheck_901_ == 0)
{
v___x_885_ = v_x_873_;
v_isShared_886_ = v_isSharedCheck_901_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_tail_883_);
lean_inc(v_head_882_);
lean_dec(v_x_873_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_901_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; 
v___x_887_ = l_Lean_Meta_getFVarFromUserName(v_head_882_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
if (lean_ptr_tag(v___x_887_) == 0)
{
lean_object* v_a_888_; lean_object* v___x_890_; 
v_a_888_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_a_888_);
lean_dec_ref_known(v___x_887_, 1);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 1, v_x_874_);
lean_ctor_set(v___x_885_, 0, v_a_888_);
v___x_890_ = v___x_885_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_a_888_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_x_874_);
v___x_890_ = v_reuseFailAlloc_892_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
v_x_873_ = v_tail_883_;
v_x_874_ = v___x_890_;
goto _start;
}
}
else
{
lean_object* v_a_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_900_; 
lean_del_object(v___x_885_);
lean_dec(v_tail_883_);
lean_dec(v_x_874_);
v_a_893_ = lean_ctor_get(v___x_887_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_900_ == 0)
{
v___x_895_ = v___x_887_;
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_a_893_);
lean_dec(v___x_887_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_898_; 
if (v_isShared_896_ == 0)
{
v___x_898_ = v___x_895_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_a_893_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
}
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = l_List_reverse___redArg(v_x_874_);
v___x_881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_881_, 0, v___x_880_);
return v___x_881_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2___boxed(lean_object* v_x_902_, lean_object* v_x_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(v_x_902_, v_x_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(lean_object* v_upperBound_910_, lean_object* v_before_911_, lean_object* v_a_912_, lean_object* v_b_913_){
_start:
{
uint8_t v___x_915_; 
v___x_915_ = lean_nat_dec_lt(v_a_912_, v_upperBound_910_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; 
lean_dec(v_a_912_);
lean_dec_ref(v_before_911_);
v___x_916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_916_, 0, v_b_913_);
return v___x_916_;
}
else
{
lean_object* v_pos_917_; lean_object* v___x_918_; uint8_t v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v_pos_917_ = lean_ctor_get(v_before_911_, 1);
lean_inc(v_pos_917_);
lean_inc(v_a_912_);
v___x_918_ = l_Lean_SubExpr_Pos_pushNthBindingDomain(v_a_912_, v_pos_917_);
v___x_919_ = 1;
v___x_920_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_insertBeforeChange(v___x_918_, v___x_919_, v_b_913_);
v___x_921_ = lean_unsigned_to_nat(1u);
v___x_922_ = lean_nat_add(v_a_912_, v___x_921_);
lean_dec(v_a_912_);
v_a_912_ = v___x_922_;
v_b_913_ = v___x_920_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg___boxed(lean_object* v_upperBound_924_, lean_object* v_before_925_, lean_object* v_a_926_, lean_object* v_b_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(v_upperBound_924_, v_before_925_, v_a_926_, v_b_927_);
lean_dec(v_upperBound_924_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
if (!lean_is_scalar(v_x_930_))
{
if (!lean_is_scalar(v_x_931_))
{
lean_object* v_head_934_; lean_object* v_tail_935_; lean_object* v_head_936_; lean_object* v_tail_937_; uint8_t v___x_938_; 
v_head_934_ = lean_ctor_get(v_x_930_, 0);
v_tail_935_ = lean_ctor_get(v_x_930_, 1);
v_head_936_ = lean_ctor_get(v_x_931_, 0);
lean_inc(v_head_936_);
v_tail_937_ = lean_ctor_get(v_x_931_, 1);
lean_inc(v_tail_937_);
lean_dec_ref_known(v_x_931_, 2);
v___x_938_ = lean_name_eq(v_head_934_, v_head_936_);
lean_dec(v_head_936_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; 
lean_dec(v_tail_937_);
v___x_939_ = lean_box(0);
return v___x_939_;
}
else
{
v_x_930_ = v_tail_935_;
v_x_931_ = v_tail_937_;
goto _start;
}
}
else
{
lean_object* v___x_933_; 
v___x_933_ = lean_box(0);
return v___x_933_;
}
}
else
{
lean_object* v___x_932_; 
v___x_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_932_, 0, v_x_931_);
return v___x_932_;
}
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0___boxed(lean_object* v_x_941_, lean_object* v_x_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(v_x_941_, v_x_942_);
lean_dec(v_x_941_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0(lean_object* v_l_u2081_944_, lean_object* v_l_u2082_945_){
_start:
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_946_ = l_List_reverse___redArg(v_l_u2081_944_);
v___x_947_ = l_List_reverse___redArg(v_l_u2082_945_);
v___x_948_ = l_List_isPrefixOf_x3f___at___00List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0_spec__0(v___x_946_, v___x_947_);
lean_dec(v___x_946_);
if (!lean_is_scalar(v___x_948_))
{
lean_object* v_val_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_957_; 
v_val_949_ = lean_ctor_get(v___x_948_, 0);
v_isSharedCheck_957_ = !lean_is_exclusive(v___x_948_);
if (v_isSharedCheck_957_ == 0)
{
v___x_951_ = v___x_948_;
v_isShared_952_ = v_isSharedCheck_957_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_val_949_);
lean_dec(v___x_948_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_957_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_953_; lean_object* v___x_955_; 
v___x_953_ = l_List_reverse___redArg(v_val_949_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 0, v___x_953_);
v___x_955_ = v___x_951_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_953_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
else
{
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(lean_object* v_snd_958_, lean_object* v_before_959_, lean_object* v_after_960_, size_t v_sz_961_, size_t v_i_962_, lean_object* v_bs_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
uint8_t v___x_969_; 
v___x_969_ = lean_usize_dec_lt(v_i_962_, v_sz_961_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; 
v___x_970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_970_, 0, v_bs_963_);
return v___x_970_;
}
else
{
lean_object* v_v_971_; lean_object* v_fst_972_; lean_object* v_snd_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_1003_; 
v_v_971_ = lean_array_uget(v_bs_963_, v_i_962_);
v_fst_972_ = lean_ctor_get(v_v_971_, 0);
v_snd_973_ = lean_ctor_get(v_v_971_, 1);
v_isSharedCheck_1003_ = !lean_is_exclusive(v_v_971_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_975_ = v_v_971_;
v_isShared_976_ = v_isSharedCheck_1003_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_snd_973_);
lean_inc(v_fst_972_);
lean_dec(v_v_971_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_1003_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v_pos_977_; lean_object* v_pos_978_; lean_object* v___x_979_; lean_object* v_bs_x27_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_985_; 
v_pos_977_ = lean_ctor_get(v_before_959_, 1);
v_pos_978_ = lean_ctor_get(v_after_960_, 1);
v___x_979_ = lean_unsigned_to_nat(0u);
v_bs_x27_980_ = lean_array_uset(v_bs_963_, v_i_962_, v___x_979_);
v___x_981_ = lean_usize_to_nat(v_i_962_);
v___x_982_ = lean_array_get_size(v_snd_958_);
v___x_983_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_982_, v___x_981_, v_pos_977_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v___x_983_);
v___x_985_ = v___x_975_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_fst_972_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v___x_983_);
v___x_985_ = v_reuseFailAlloc_1002_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_986_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_982_, v___x_981_, v_pos_978_);
lean_dec(v___x_981_);
v___x_987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_987_, 0, v_snd_973_);
lean_ctor_set(v___x_987_, 1, v___x_986_);
v___x_988_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_985_, v___x_987_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
if (lean_ptr_tag(v___x_988_) == 0)
{
lean_object* v_a_989_; size_t v___x_990_; size_t v___x_991_; lean_object* v___x_992_; 
v_a_989_ = lean_ctor_get(v___x_988_, 0);
lean_inc(v_a_989_);
lean_dec_ref_known(v___x_988_, 1);
v___x_990_ = ((size_t)1ULL);
v___x_991_ = lean_usize_add(v_i_962_, v___x_990_);
v___x_992_ = lean_array_uset(v_bs_x27_980_, v_i_962_, v_a_989_);
v_i_962_ = v___x_991_;
v_bs_963_ = v___x_992_;
goto _start;
}
else
{
lean_object* v_a_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1001_; 
lean_dec_ref(v_bs_x27_980_);
v_a_994_ = lean_ctor_get(v___x_988_, 0);
v_isSharedCheck_1001_ = !lean_is_exclusive(v___x_988_);
if (v_isSharedCheck_1001_ == 0)
{
v___x_996_ = v___x_988_;
v_isShared_997_ = v_isSharedCheck_1001_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_a_994_);
lean_dec(v___x_988_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1001_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_999_; 
if (v_isShared_997_ == 0)
{
v___x_999_ = v___x_996_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_a_994_);
v___x_999_ = v_reuseFailAlloc_1000_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
return v___x_999_;
}
}
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1(void){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1007_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__0));
v___x_1008_ = l_Lean_stringToMessageData(v___x_1007_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0___boxed(lean_object* v_body_1009_, lean_object* v_pos_1010_, lean_object* v_body_1011_, lean_object* v_pos_1012_, lean_object* v_x_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v_res_1019_; 
v_res_1019_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0(v_body_1009_, v_pos_1010_, v_body_1011_, v_pos_1012_, v_x_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
lean_dec(v___y_1017_);
lean_dec_ref(v___y_1016_);
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec_ref(v_x_1013_);
lean_dec(v_pos_1012_);
lean_dec_ref(v_body_1011_);
lean_dec(v_pos_1010_);
lean_dec_ref(v_body_1009_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(lean_object* v_before_1020_, lean_object* v_after_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_){
_start:
{
lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v_a_1033_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v_a_1044_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v_expr_1095_; 
v_expr_1095_ = lean_ctor_get(v_before_1020_, 0);
if (lean_ptr_tag(v_expr_1095_) == 7)
{
lean_object* v_pos_1096_; lean_object* v_binderName_1097_; lean_object* v_binderType_1098_; lean_object* v_body_1099_; uint8_t v_binderInfo_1100_; lean_object* v_expr_1101_; lean_object* v_pos_1102_; lean_object* v___y_1104_; lean_object* v___y_1105_; lean_object* v___y_1106_; lean_object* v___y_1107_; 
v_pos_1096_ = lean_ctor_get(v_before_1020_, 1);
v_binderName_1097_ = lean_ctor_get(v_expr_1095_, 0);
v_binderType_1098_ = lean_ctor_get(v_expr_1095_, 1);
v_body_1099_ = lean_ctor_get(v_expr_1095_, 2);
v_binderInfo_1100_ = lean_ctor_get_uint8(v_expr_1095_, sizeof(void*)*3 + 8);
v_expr_1101_ = lean_ctor_get(v_after_1021_, 0);
v_pos_1102_ = lean_ctor_get(v_after_1021_, 1);
if (lean_ptr_tag(v_expr_1101_) == 7)
{
lean_object* v_binderName_1128_; lean_object* v_binderType_1129_; lean_object* v_body_1130_; uint8_t v_binderInfo_1131_; uint8_t v___x_1132_; 
v_binderName_1128_ = lean_ctor_get(v_expr_1101_, 0);
v_binderType_1129_ = lean_ctor_get(v_expr_1101_, 1);
v_body_1130_ = lean_ctor_get(v_expr_1101_, 2);
v_binderInfo_1131_ = lean_ctor_get_uint8(v_expr_1101_, sizeof(void*)*3 + 8);
v___x_1132_ = lean_name_eq(v_binderName_1097_, v_binderName_1128_);
if (v___x_1132_ == 0)
{
v___y_1104_ = v_a_1022_;
v___y_1105_ = v_a_1023_;
v___y_1106_ = v_a_1024_;
v___y_1107_ = v_a_1025_;
goto v___jp_1103_;
}
else
{
uint8_t v___x_1133_; 
v___x_1133_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1100_, v_binderInfo_1131_);
if (v___x_1133_ == 0)
{
v___y_1104_ = v_a_1022_;
v___y_1105_ = v_a_1023_;
v___y_1106_ = v_a_1024_;
v___y_1107_ = v_a_1025_;
goto v___jp_1103_;
}
else
{
lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1181_; 
lean_inc_ref(v_body_1130_);
lean_inc_ref(v_binderType_1129_);
lean_inc(v_pos_1102_);
lean_inc_ref(v_body_1099_);
lean_inc_ref(v_binderType_1098_);
lean_inc(v_binderName_1097_);
lean_inc(v_pos_1096_);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_before_1020_);
if (v_isSharedCheck_1181_ == 0)
{
lean_object* v_unused_1182_; lean_object* v_unused_1183_; 
v_unused_1182_ = lean_ctor_get(v_before_1020_, 1);
lean_dec(v_unused_1182_);
v_unused_1183_ = lean_ctor_get(v_before_1020_, 0);
lean_dec(v_unused_1183_);
v___x_1135_ = v_before_1020_;
v_isShared_1136_ = v_isSharedCheck_1181_;
goto v_resetjp_1134_;
}
else
{
lean_dec(v_before_1020_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1181_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1178_; 
v_isSharedCheck_1178_ = !lean_is_exclusive(v_after_1021_);
if (v_isSharedCheck_1178_ == 0)
{
lean_object* v_unused_1179_; lean_object* v_unused_1180_; 
v_unused_1179_ = lean_ctor_get(v_after_1021_, 1);
lean_dec(v_unused_1179_);
v_unused_1180_ = lean_ctor_get(v_after_1021_, 0);
lean_dec(v_unused_1180_);
v___x_1138_ = v_after_1021_;
v_isShared_1139_ = v_isSharedCheck_1178_;
goto v_resetjp_1137_;
}
else
{
lean_dec(v_after_1021_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1178_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___f_1140_; lean_object* v___x_1141_; lean_object* v___x_1143_; 
lean_inc(v_pos_1102_);
lean_inc(v_pos_1096_);
v___f_1140_ = lean_alloc_closure((void*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1140_, 0, v_body_1099_);
lean_closure_set(v___f_1140_, 1, v_pos_1096_);
lean_closure_set(v___f_1140_, 2, v_body_1130_);
lean_closure_set(v___f_1140_, 3, v_pos_1102_);
v___x_1141_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1096_);
lean_inc_ref(v_binderType_1098_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 1, v___x_1141_);
lean_ctor_set(v___x_1138_, 0, v_binderType_1098_);
v___x_1143_ = v___x_1138_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v_binderType_1098_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v___x_1141_);
v___x_1143_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
lean_object* v___x_1144_; lean_object* v___x_1146_; 
v___x_1144_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1102_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v___x_1144_);
lean_ctor_set(v___x_1135_, 0, v_binderType_1129_);
v___x_1146_ = v___x_1135_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_binderType_1129_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v___x_1144_);
v___x_1146_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
lean_object* v___x_1147_; 
v___x_1147_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1143_, v___x_1146_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
if (lean_ptr_tag(v___x_1147_) == 0)
{
lean_object* v_a_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1175_; 
v_a_1148_ = lean_ctor_get(v___x_1147_, 0);
v_isSharedCheck_1175_ = !lean_is_exclusive(v___x_1147_);
if (v_isSharedCheck_1175_ == 0)
{
v___x_1150_ = v___x_1147_;
v_isShared_1151_ = v_isSharedCheck_1175_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_a_1148_);
lean_dec(v___x_1147_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1175_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
uint8_t v___x_1152_; 
v___x_1152_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(v_a_1148_);
if (v___x_1152_ == 0)
{
lean_object* v_changesBefore_1153_; lean_object* v_changesAfter_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; uint8_t v___x_1157_; lean_object* v___x_1158_; lean_object* v_changesBefore_1159_; lean_object* v_changesAfter_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1172_; 
lean_dec_ref(v___f_1140_);
lean_dec_ref(v_binderType_1098_);
lean_dec(v_binderName_1097_);
v_changesBefore_1153_ = lean_ctor_get(v_a_1148_, 0);
lean_inc(v_changesBefore_1153_);
v_changesAfter_1154_ = lean_ctor_get(v_a_1148_, 1);
lean_inc(v_changesAfter_1154_);
lean_dec(v_a_1148_);
v___x_1155_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1096_);
lean_dec(v_pos_1096_);
v___x_1156_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1102_);
lean_dec(v_pos_1102_);
v___x_1157_ = 0;
v___x_1158_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v___x_1155_, v___x_1156_, v___x_1157_);
v_changesBefore_1159_ = lean_ctor_get(v___x_1158_, 0);
v_changesAfter_1160_ = lean_ctor_get(v___x_1158_, 1);
v_isSharedCheck_1172_ = !lean_is_exclusive(v___x_1158_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1162_ = v___x_1158_;
v_isShared_1163_ = v_isSharedCheck_1172_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_changesAfter_1160_);
lean_inc(v_changesBefore_1159_);
lean_dec(v___x_1158_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1172_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1167_; 
v___x_1164_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesBefore_1153_, v_changesBefore_1159_);
v___x_1165_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesAfter_1154_, v_changesAfter_1160_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 1, v___x_1165_);
lean_ctor_set(v___x_1162_, 0, v___x_1164_);
v___x_1167_ = v___x_1162_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v___x_1164_);
lean_ctor_set(v_reuseFailAlloc_1171_, 1, v___x_1165_);
v___x_1167_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
lean_object* v___x_1169_; 
if (v_isShared_1151_ == 0)
{
lean_ctor_set(v___x_1150_, 0, v___x_1167_);
v___x_1169_ = v___x_1150_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1167_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
else
{
uint8_t v___x_1173_; lean_object* v___x_1174_; 
lean_del_object(v___x_1150_);
lean_dec(v_a_1148_);
lean_dec(v_pos_1102_);
lean_dec(v_pos_1096_);
v___x_1173_ = 0;
v___x_1174_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__6___redArg(v_binderName_1097_, v_binderInfo_1100_, v_binderType_1098_, v___f_1140_, v___x_1173_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
return v___x_1174_;
}
}
}
else
{
lean_dec_ref(v___f_1140_);
lean_dec(v_pos_1102_);
lean_dec_ref(v_binderType_1098_);
lean_dec(v_binderName_1097_);
lean_dec(v_pos_1096_);
return v___x_1147_;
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
v___y_1104_ = v_a_1022_;
v___y_1105_ = v_a_1023_;
v___y_1106_ = v_a_1024_;
v___y_1107_ = v_a_1025_;
goto v___jp_1103_;
}
v___jp_1103_:
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1108_ = l_Lean_Expr_getForallBinderNames(v_expr_1101_);
v___x_1109_ = l_Lean_Expr_getForallBinderNames(v_expr_1095_);
v___x_1110_ = l_List_isSuffixOf_x3f___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__0(v___x_1108_, v___x_1109_);
if (lean_obj_tag(v___x_1110_) == 1)
{
lean_object* v_val_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v_val_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_val_1111_);
lean_dec_ref_known(v___x_1110_, 1);
v___x_1112_ = l_List_lengthTR___redArg(v_val_1111_);
v___x_1113_ = lean_unsigned_to_nat(0u);
v___x_1114_ = lean_nat_dec_eq(v___x_1112_, v___x_1113_);
lean_dec(v___x_1112_);
if (v___x_1114_ == 0)
{
lean_inc(v_pos_1096_);
lean_inc_ref(v_expr_1095_);
v___y_1058_ = v_expr_1095_;
v___y_1059_ = v_val_1111_;
v___y_1060_ = v_pos_1096_;
v___y_1061_ = v___y_1104_;
v___y_1062_ = v___y_1105_;
v___y_1063_ = v___y_1106_;
v___y_1064_ = v___y_1107_;
goto v___jp_1057_;
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1, &l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___closed__1);
v___x_1116_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_1115_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
if (lean_ptr_tag(v___x_1116_) == 0)
{
lean_dec_ref_known(v___x_1116_, 1);
lean_inc(v_pos_1096_);
lean_inc_ref(v_expr_1095_);
v___y_1058_ = v_expr_1095_;
v___y_1059_ = v_val_1111_;
v___y_1060_ = v_pos_1096_;
v___y_1061_ = v___y_1104_;
v___y_1062_ = v___y_1105_;
v___y_1063_ = v___y_1106_;
v___y_1064_ = v___y_1107_;
goto v___jp_1057_;
}
else
{
lean_object* v_a_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1124_; 
lean_dec(v_val_1111_);
lean_dec_ref(v_after_1021_);
lean_dec_ref(v_before_1020_);
v_a_1117_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1119_ = v___x_1116_;
v_isShared_1120_ = v_isSharedCheck_1124_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_a_1117_);
lean_dec(v___x_1116_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1124_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1122_; 
if (v_isShared_1120_ == 0)
{
v___x_1122_ = v___x_1119_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v_a_1117_);
v___x_1122_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
return v___x_1122_;
}
}
}
}
}
else
{
uint8_t v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
lean_dec(v___x_1110_);
v___x_1125_ = 0;
v___x_1126_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1020_, v_after_1021_, v___x_1125_);
v___x_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
return v___x_1127_;
}
}
}
else
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
lean_dec_ref(v_after_1021_);
lean_dec_ref(v_before_1020_);
v___x_1184_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v___x_1185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
return v___x_1185_;
}
v___jp_1027_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1034_ = lean_unsigned_to_nat(0u);
v___x_1035_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(v___y_1030_, v_before_1020_, v___x_1034_, v_a_1033_);
lean_dec(v___y_1030_);
return v___x_1035_;
}
v___jp_1036_:
{
uint8_t v___x_1045_; 
v___x_1045_ = l_Lean_Exception_isInterrupt(v_a_1044_);
if (v___x_1045_ == 0)
{
uint8_t v___x_1046_; 
v___x_1046_ = l_Lean_Exception_isRuntime(v_a_1044_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; 
lean_dec_ref(v___y_1043_);
v___x_1047_ = l_Lean_Meta_SavedState_restore___redArg(v___y_1041_, v___y_1042_, v___y_1040_);
if (lean_ptr_tag(v___x_1047_) == 0)
{
lean_object* v___x_1048_; 
lean_dec_ref_known(v___x_1047_, 1);
v___x_1048_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v___y_1028_ = v___y_1037_;
v___y_1029_ = v___y_1038_;
v___y_1030_ = v___y_1039_;
v___y_1031_ = v___y_1040_;
v___y_1032_ = v___y_1042_;
v_a_1033_ = v___x_1048_;
goto v___jp_1027_;
}
else
{
lean_object* v_a_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1056_; 
lean_dec(v___y_1039_);
lean_dec_ref(v_before_1020_);
v_a_1049_ = lean_ctor_get(v___x_1047_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1051_ = v___x_1047_;
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_a_1049_);
lean_dec(v___x_1047_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1056_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1054_; 
if (v_isShared_1052_ == 0)
{
v___x_1054_ = v___x_1051_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_a_1049_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
}
}
else
{
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1039_);
lean_dec_ref(v_before_1020_);
return v___y_1043_;
}
}
else
{
lean_dec_ref(v_a_1044_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1039_);
lean_dec_ref(v_before_1020_);
return v___y_1043_;
}
}
v___jp_1057_:
{
lean_object* v___x_1065_; lean_object* v_body_u2080_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1065_ = l_List_lengthTR___redArg(v___y_1059_);
lean_inc(v___x_1065_);
v_body_u2080_1066_ = l_Lean_Expr_getForallBodyMaxDepth(v___x_1065_, v___y_1058_);
lean_dec_ref(v___y_1058_);
v___x_1067_ = lean_box(0);
v___x_1068_ = l_Lean_Meta_saveState___redArg(v___y_1062_, v___y_1064_);
if (lean_ptr_tag(v___x_1068_) == 0)
{
lean_object* v_a_1069_; lean_object* v___x_1070_; 
v_a_1069_ = lean_ctor_get(v___x_1068_, 0);
lean_inc(v_a_1069_);
lean_dec_ref_known(v___x_1068_, 1);
v___x_1070_ = l_List_mapM_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__2(v___y_1059_, v___x_1067_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
if (lean_ptr_tag(v___x_1070_) == 0)
{
lean_object* v_a_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_a_1071_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_a_1071_);
lean_dec_ref_known(v___x_1070_, 1);
v___x_1072_ = lean_array_mk(v_a_1071_);
v___x_1073_ = lean_expr_instantiate_rev(v_body_u2080_1066_, v___x_1072_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v_body_u2080_1066_);
lean_inc(v___x_1065_);
v___x_1074_ = l_Lean_SubExpr_Pos_pushNthBindingBody(v___x_1065_, v___y_1060_);
v___x_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1073_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1075_, v_after_1021_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
if (lean_ptr_tag(v___x_1076_) == 0)
{
lean_object* v_a_1077_; 
lean_dec(v_a_1069_);
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_a_1077_);
lean_dec_ref_known(v___x_1076_, 1);
v___y_1028_ = v___y_1061_;
v___y_1029_ = v___y_1063_;
v___y_1030_ = v___x_1065_;
v___y_1031_ = v___y_1064_;
v___y_1032_ = v___y_1062_;
v_a_1033_ = v_a_1077_;
goto v___jp_1027_;
}
else
{
lean_object* v_a_1078_; 
v_a_1078_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_a_1078_);
v___y_1037_ = v___y_1061_;
v___y_1038_ = v___y_1063_;
v___y_1039_ = v___x_1065_;
v___y_1040_ = v___y_1064_;
v___y_1041_ = v_a_1069_;
v___y_1042_ = v___y_1062_;
v___y_1043_ = v___x_1076_;
v_a_1044_ = v_a_1078_;
goto v___jp_1036_;
}
}
else
{
lean_object* v_a_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1086_; 
lean_dec_ref(v_body_u2080_1066_);
lean_dec(v___y_1060_);
lean_dec_ref(v_after_1021_);
v_a_1079_ = lean_ctor_get(v___x_1070_, 0);
v_isSharedCheck_1086_ = !lean_is_exclusive(v___x_1070_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1081_ = v___x_1070_;
v_isShared_1082_ = v_isSharedCheck_1086_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_a_1079_);
lean_dec(v___x_1070_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1086_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1084_; 
lean_inc(v_a_1079_);
if (v_isShared_1082_ == 0)
{
v___x_1084_ = v___x_1081_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_a_1079_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
v___y_1037_ = v___y_1061_;
v___y_1038_ = v___y_1063_;
v___y_1039_ = v___x_1065_;
v___y_1040_ = v___y_1064_;
v___y_1041_ = v_a_1069_;
v___y_1042_ = v___y_1062_;
v___y_1043_ = v___x_1084_;
v_a_1044_ = v_a_1079_;
goto v___jp_1036_;
}
}
}
}
else
{
lean_object* v_a_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1094_; 
lean_dec_ref(v_body_u2080_1066_);
lean_dec(v___x_1065_);
lean_dec(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v_after_1021_);
lean_dec_ref(v_before_1020_);
v_a_1087_ = lean_ctor_get(v___x_1068_, 0);
v_isSharedCheck_1094_ = !lean_is_exclusive(v___x_1068_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1089_ = v___x_1068_;
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_a_1087_);
lean_dec(v___x_1068_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1092_; 
if (v_isShared_1090_ == 0)
{
v___x_1092_ = v___x_1089_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_a_1087_);
v___x_1092_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
return v___x_1092_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(lean_object* v_before_1186_, lean_object* v_after_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v_fst_1204_; lean_object* v_snd_1205_; lean_object* v_expr_1247_; lean_object* v_pos_1248_; lean_object* v_fst_1250_; lean_object* v_snd_1251_; lean_object* v_expr_1257_; lean_object* v_pos_1258_; lean_object* v_e_u2081_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; uint8_t v___x_1267_; 
v_expr_1247_ = lean_ctor_get(v_before_1186_, 0);
v_pos_1248_ = lean_ctor_get(v_before_1186_, 1);
v_expr_1257_ = lean_ctor_get(v_after_1187_, 0);
v_pos_1258_ = lean_ctor_get(v_after_1187_, 1);
v___x_1267_ = lean_expr_eqv(v_expr_1247_, v_expr_1257_);
if (v___x_1267_ == 0)
{
switch(lean_ptr_tag(v_expr_1247_))
{
case 10:
{
lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1276_; 
lean_inc_ref(v_expr_1247_);
lean_inc(v_pos_1248_);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_before_1186_);
if (v_isSharedCheck_1276_ == 0)
{
lean_object* v_unused_1277_; lean_object* v_unused_1278_; 
v_unused_1277_ = lean_ctor_get(v_before_1186_, 1);
lean_dec(v_unused_1277_);
v_unused_1278_ = lean_ctor_get(v_before_1186_, 0);
lean_dec(v_unused_1278_);
v___x_1269_ = v_before_1186_;
v_isShared_1270_ = v_isSharedCheck_1276_;
goto v_resetjp_1268_;
}
else
{
lean_dec(v_before_1186_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1276_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v_expr_1271_; lean_object* v___x_1273_; 
v_expr_1271_ = lean_ctor_get(v_expr_1247_, 1);
lean_inc_ref(v_expr_1271_);
lean_dec_ref_known(v_expr_1247_, 2);
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v_expr_1271_);
v___x_1273_ = v___x_1269_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_expr_1271_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v_pos_1248_);
v___x_1273_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
v_before_1186_ = v___x_1273_;
goto _start;
}
}
}
case 5:
{
switch(lean_ptr_tag(v_expr_1257_))
{
case 10:
{
lean_object* v_expr_1279_; 
lean_inc_ref(v_expr_1257_);
lean_inc(v_pos_1258_);
lean_dec_ref(v_after_1187_);
v_expr_1279_ = lean_ctor_get(v_expr_1257_, 1);
lean_inc_ref(v_expr_1279_);
lean_dec_ref_known(v_expr_1257_, 2);
v_e_u2081_1260_ = v_expr_1279_;
v___y_1261_ = v_a_1188_;
v___y_1262_ = v_a_1189_;
v___y_1263_ = v_a_1190_;
v___y_1264_ = v_a_1191_;
goto v___jp_1259_;
}
case 5:
{
lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1280_ = l_Lean_Expr_getAppFn(v_expr_1257_);
v___x_1281_ = l_Lean_Expr_isApp(v_expr_1257_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; 
v___x_1282_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0));
v_fst_1250_ = v___x_1280_;
v_snd_1251_ = v___x_1282_;
goto v___jp_1249_;
}
else
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = l_Lean_Expr_getAppNumArgs(v_expr_1257_);
v___x_1284_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1283_, v_expr_1257_);
lean_dec(v___x_1283_);
v_fst_1250_ = v___x_1280_;
v_snd_1251_ = v___x_1284_;
goto v___jp_1249_;
}
}
default: 
{
goto v___jp_1193_;
}
}
}
case 7:
{
if (lean_ptr_tag(v_expr_1257_) == 10)
{
lean_object* v_expr_1285_; 
lean_inc_ref(v_expr_1257_);
lean_inc(v_pos_1258_);
lean_dec_ref(v_after_1187_);
v_expr_1285_ = lean_ctor_get(v_expr_1257_, 1);
lean_inc_ref(v_expr_1285_);
lean_dec_ref_known(v_expr_1257_, 2);
v_e_u2081_1260_ = v_expr_1285_;
v___y_1261_ = v_a_1188_;
v___y_1262_ = v_a_1189_;
v___y_1263_ = v_a_1190_;
v___y_1264_ = v_a_1191_;
goto v___jp_1259_;
}
else
{
lean_object* v___x_1286_; 
v___x_1286_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(v_before_1186_, v_after_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
return v___x_1286_;
}
}
case 6:
{
switch(lean_ptr_tag(v_expr_1257_))
{
case 10:
{
lean_object* v_expr_1287_; 
lean_inc_ref(v_expr_1257_);
lean_inc(v_pos_1258_);
lean_dec_ref(v_after_1187_);
v_expr_1287_ = lean_ctor_get(v_expr_1257_, 1);
lean_inc_ref(v_expr_1287_);
lean_dec_ref_known(v_expr_1257_, 2);
v_e_u2081_1260_ = v_expr_1287_;
v___y_1261_ = v_a_1188_;
v___y_1262_ = v_a_1189_;
v___y_1263_ = v_a_1190_;
v___y_1264_ = v_a_1191_;
goto v___jp_1259_;
}
case 6:
{
lean_object* v_binderName_1288_; lean_object* v_binderType_1289_; lean_object* v_body_1290_; uint8_t v_binderInfo_1291_; lean_object* v_binderName_1292_; lean_object* v_binderType_1293_; lean_object* v_body_1294_; uint8_t v_binderInfo_1295_; uint8_t v___x_1296_; 
v_binderName_1288_ = lean_ctor_get(v_expr_1247_, 0);
v_binderType_1289_ = lean_ctor_get(v_expr_1247_, 1);
v_body_1290_ = lean_ctor_get(v_expr_1247_, 2);
v_binderInfo_1291_ = lean_ctor_get_uint8(v_expr_1247_, sizeof(void*)*3 + 8);
v_binderName_1292_ = lean_ctor_get(v_expr_1257_, 0);
v_binderType_1293_ = lean_ctor_get(v_expr_1257_, 1);
v_body_1294_ = lean_ctor_get(v_expr_1257_, 2);
v_binderInfo_1295_ = lean_ctor_get_uint8(v_expr_1257_, sizeof(void*)*3 + 8);
v___x_1296_ = lean_name_eq(v_binderName_1288_, v_binderName_1292_);
if (v___x_1296_ == 0)
{
goto v___jp_1239_;
}
else
{
uint8_t v___x_1297_; 
v___x_1297_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1291_, v_binderInfo_1295_);
if (v___x_1297_ == 0)
{
goto v___jp_1239_;
}
else
{
lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1347_; 
lean_inc_ref(v_body_1294_);
lean_inc_ref(v_binderType_1293_);
lean_inc_ref(v_body_1290_);
lean_inc_ref(v_binderType_1289_);
lean_inc(v_pos_1258_);
lean_inc(v_pos_1248_);
v_isSharedCheck_1347_ = !lean_is_exclusive(v_before_1186_);
if (v_isSharedCheck_1347_ == 0)
{
lean_object* v_unused_1348_; lean_object* v_unused_1349_; 
v_unused_1348_ = lean_ctor_get(v_before_1186_, 1);
lean_dec(v_unused_1348_);
v_unused_1349_ = lean_ctor_get(v_before_1186_, 0);
lean_dec(v_unused_1349_);
v___x_1299_ = v_before_1186_;
v_isShared_1300_ = v_isSharedCheck_1347_;
goto v_resetjp_1298_;
}
else
{
lean_dec(v_before_1186_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1347_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1344_; 
v_isSharedCheck_1344_ = !lean_is_exclusive(v_after_1187_);
if (v_isSharedCheck_1344_ == 0)
{
lean_object* v_unused_1345_; lean_object* v_unused_1346_; 
v_unused_1345_ = lean_ctor_get(v_after_1187_, 1);
lean_dec(v_unused_1345_);
v_unused_1346_ = lean_ctor_get(v_after_1187_, 0);
lean_dec(v_unused_1346_);
v___x_1302_ = v_after_1187_;
v_isShared_1303_ = v_isSharedCheck_1344_;
goto v_resetjp_1301_;
}
else
{
lean_dec(v_after_1187_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1344_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1248_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 1, v___x_1304_);
lean_ctor_set(v___x_1302_, 0, v_binderType_1289_);
v___x_1306_ = v___x_1302_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_binderType_1289_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v___x_1304_);
v___x_1306_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1307_; lean_object* v___x_1309_; 
v___x_1307_ = l_Lean_SubExpr_Pos_pushBindingDomain(v_pos_1258_);
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 1, v___x_1307_);
lean_ctor_set(v___x_1299_, 0, v_binderType_1293_);
v___x_1309_ = v___x_1299_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_binderType_1293_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v___x_1307_);
v___x_1309_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
lean_object* v___x_1310_; 
v___x_1310_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1306_, v___x_1309_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
if (lean_ptr_tag(v___x_1310_) == 0)
{
lean_object* v_a_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1341_; 
v_a_1311_ = lean_ctor_get(v___x_1310_, 0);
v_isSharedCheck_1341_ = !lean_is_exclusive(v___x_1310_);
if (v_isSharedCheck_1341_ == 0)
{
v___x_1313_ = v___x_1310_;
v_isShared_1314_ = v_isSharedCheck_1341_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_a_1311_);
lean_dec(v___x_1310_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1341_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
uint8_t v___x_1315_; 
v___x_1315_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_isEmpty(v_a_1311_);
if (v___x_1315_ == 0)
{
lean_object* v_changesBefore_1316_; lean_object* v_changesAfter_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; lean_object* v___x_1321_; lean_object* v_changesBefore_1322_; lean_object* v_changesAfter_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1335_; 
lean_dec_ref(v_body_1294_);
lean_dec_ref(v_body_1290_);
v_changesBefore_1316_ = lean_ctor_get(v_a_1311_, 0);
lean_inc(v_changesBefore_1316_);
v_changesAfter_1317_ = lean_ctor_get(v_a_1311_, 1);
lean_inc(v_changesAfter_1317_);
lean_dec(v_a_1311_);
v___x_1318_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1248_);
lean_dec(v_pos_1248_);
v___x_1319_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1258_);
lean_dec(v_pos_1258_);
v___x_1320_ = 0;
v___x_1321_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChangePos(v___x_1318_, v___x_1319_, v___x_1320_);
v_changesBefore_1322_ = lean_ctor_get(v___x_1321_, 0);
v_changesAfter_1323_ = lean_ctor_get(v___x_1321_, 1);
v_isSharedCheck_1335_ = !lean_is_exclusive(v___x_1321_);
if (v_isSharedCheck_1335_ == 0)
{
v___x_1325_ = v___x_1321_;
v_isShared_1326_ = v_isSharedCheck_1335_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_changesAfter_1323_);
lean_inc(v_changesBefore_1322_);
lean_dec(v___x_1321_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1335_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1330_; 
v___x_1327_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesBefore_1316_, v_changesBefore_1322_);
v___x_1328_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_changesAfter_1317_, v_changesAfter_1323_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 1, v___x_1328_);
lean_ctor_set(v___x_1325_, 0, v___x_1327_);
v___x_1330_ = v___x_1325_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1327_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v___x_1328_);
v___x_1330_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v___x_1332_; 
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 0, v___x_1330_);
v___x_1332_ = v___x_1313_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v___x_1330_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
}
else
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
lean_del_object(v___x_1313_);
lean_dec(v_a_1311_);
v___x_1336_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1248_);
lean_dec(v_pos_1248_);
v___x_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1337_, 0, v_body_1290_);
lean_ctor_set(v___x_1337_, 1, v___x_1336_);
v___x_1338_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1258_);
lean_dec(v_pos_1258_);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v_body_1294_);
lean_ctor_set(v___x_1339_, 1, v___x_1338_);
v_before_1186_ = v___x_1337_;
v_after_1187_ = v___x_1339_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_body_1294_);
lean_dec_ref(v_body_1290_);
lean_dec(v_pos_1258_);
lean_dec(v_pos_1248_);
return v___x_1310_;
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
goto v___jp_1193_;
}
}
}
case 11:
{
switch(lean_ptr_tag(v_expr_1257_))
{
case 10:
{
lean_object* v_expr_1350_; 
lean_inc_ref(v_expr_1257_);
lean_inc(v_pos_1258_);
lean_dec_ref(v_after_1187_);
v_expr_1350_ = lean_ctor_get(v_expr_1257_, 1);
lean_inc_ref(v_expr_1350_);
lean_dec_ref_known(v_expr_1257_, 2);
v_e_u2081_1260_ = v_expr_1350_;
v___y_1261_ = v_a_1188_;
v___y_1262_ = v_a_1189_;
v___y_1263_ = v_a_1190_;
v___y_1264_ = v_a_1191_;
goto v___jp_1259_;
}
case 11:
{
lean_object* v_typeName_1351_; lean_object* v_idx_1352_; lean_object* v_struct_1353_; lean_object* v_typeName_1354_; lean_object* v_idx_1355_; lean_object* v_struct_1356_; uint8_t v___x_1357_; 
v_typeName_1351_ = lean_ctor_get(v_expr_1247_, 0);
v_idx_1352_ = lean_ctor_get(v_expr_1247_, 1);
v_struct_1353_ = lean_ctor_get(v_expr_1247_, 2);
v_typeName_1354_ = lean_ctor_get(v_expr_1257_, 0);
v_idx_1355_ = lean_ctor_get(v_expr_1257_, 1);
v_struct_1356_ = lean_ctor_get(v_expr_1257_, 2);
v___x_1357_ = lean_name_eq(v_typeName_1351_, v_typeName_1354_);
if (v___x_1357_ == 0)
{
goto v___jp_1243_;
}
else
{
uint8_t v___x_1358_; 
v___x_1358_ = lean_nat_dec_eq(v_idx_1352_, v_idx_1355_);
if (v___x_1358_ == 0)
{
goto v___jp_1243_;
}
else
{
lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1377_; 
lean_inc_ref(v_struct_1356_);
lean_inc_ref(v_struct_1353_);
lean_inc(v_pos_1258_);
lean_inc(v_pos_1248_);
v_isSharedCheck_1377_ = !lean_is_exclusive(v_before_1186_);
if (v_isSharedCheck_1377_ == 0)
{
lean_object* v_unused_1378_; lean_object* v_unused_1379_; 
v_unused_1378_ = lean_ctor_get(v_before_1186_, 1);
lean_dec(v_unused_1378_);
v_unused_1379_ = lean_ctor_get(v_before_1186_, 0);
lean_dec(v_unused_1379_);
v___x_1360_ = v_before_1186_;
v_isShared_1361_ = v_isSharedCheck_1377_;
goto v_resetjp_1359_;
}
else
{
lean_dec(v_before_1186_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1377_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1374_; 
v_isSharedCheck_1374_ = !lean_is_exclusive(v_after_1187_);
if (v_isSharedCheck_1374_ == 0)
{
lean_object* v_unused_1375_; lean_object* v_unused_1376_; 
v_unused_1375_ = lean_ctor_get(v_after_1187_, 1);
lean_dec(v_unused_1375_);
v_unused_1376_ = lean_ctor_get(v_after_1187_, 0);
lean_dec(v_unused_1376_);
v___x_1363_ = v_after_1187_;
v_isShared_1364_ = v_isSharedCheck_1374_;
goto v_resetjp_1362_;
}
else
{
lean_dec(v_after_1187_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1374_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1365_; lean_object* v___x_1367_; 
v___x_1365_ = l_Lean_SubExpr_Pos_pushProj(v_pos_1248_);
lean_dec(v_pos_1248_);
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 1, v___x_1365_);
lean_ctor_set(v___x_1363_, 0, v_struct_1353_);
v___x_1367_ = v___x_1363_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_struct_1353_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v___x_1365_);
v___x_1367_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1368_; lean_object* v___x_1370_; 
v___x_1368_ = l_Lean_SubExpr_Pos_pushProj(v_pos_1258_);
lean_dec(v_pos_1258_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v___x_1368_);
lean_ctor_set(v___x_1360_, 0, v_struct_1356_);
v___x_1370_ = v___x_1360_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_struct_1356_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v___x_1368_);
v___x_1370_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
v_before_1186_ = v___x_1367_;
v_after_1187_ = v___x_1370_;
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
goto v___jp_1193_;
}
}
}
default: 
{
if (lean_ptr_tag(v_expr_1257_) == 10)
{
lean_object* v_expr_1380_; 
lean_inc_ref(v_expr_1257_);
lean_inc(v_pos_1258_);
lean_dec_ref(v_after_1187_);
v_expr_1380_ = lean_ctor_get(v_expr_1257_, 1);
lean_inc_ref(v_expr_1380_);
lean_dec_ref_known(v_expr_1257_, 2);
v_e_u2081_1260_ = v_expr_1380_;
v___y_1261_ = v_a_1188_;
v___y_1262_ = v_a_1189_;
v___y_1263_ = v_a_1190_;
v___y_1264_ = v_a_1191_;
goto v___jp_1259_;
}
else
{
goto v___jp_1193_;
}
}
}
}
else
{
lean_object* v___x_1381_; lean_object* v___x_1382_; 
lean_dec_ref(v_after_1187_);
lean_dec_ref(v_before_1186_);
v___x_1381_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v___x_1382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
return v___x_1382_;
}
v___jp_1193_:
{
uint8_t v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___x_1194_ = 0;
v___x_1195_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1186_, v_after_1187_, v___x_1194_);
v___x_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
return v___x_1196_;
}
v___jp_1197_:
{
uint8_t v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1198_ = 0;
v___x_1199_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1186_, v_after_1187_, v___x_1198_);
v___x_1200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
return v___x_1200_;
}
v___jp_1201_:
{
uint8_t v___x_1206_; 
v___x_1206_ = lean_expr_eqv(v___y_1203_, v_fst_1204_);
lean_dec_ref(v_fst_1204_);
lean_dec_ref(v___y_1203_);
if (v___x_1206_ == 0)
{
lean_dec_ref(v_snd_1205_);
lean_dec_ref(v___y_1202_);
goto v___jp_1197_;
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1207_ = lean_array_get_size(v___y_1202_);
v___x_1208_ = lean_array_get_size(v_snd_1205_);
v___x_1209_ = lean_nat_dec_eq(v___x_1207_, v___x_1208_);
if (v___x_1209_ == 0)
{
lean_dec_ref(v_snd_1205_);
lean_dec_ref(v___y_1202_);
goto v___jp_1197_;
}
else
{
lean_object* v_args_1210_; size_t v_sz_1211_; size_t v___x_1212_; lean_object* v___x_1213_; 
v_args_1210_ = l_Array_zip___redArg(v___y_1202_, v_snd_1205_);
lean_dec_ref(v_snd_1205_);
v_sz_1211_ = lean_array_size(v_args_1210_);
v___x_1212_ = ((size_t)0ULL);
v___x_1213_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(v___y_1202_, v_before_1186_, v_after_1187_, v_sz_1211_, v___x_1212_, v_args_1210_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
lean_dec_ref(v_after_1187_);
lean_dec_ref(v_before_1186_);
lean_dec_ref(v___y_1202_);
if (lean_ptr_tag(v___x_1213_) == 0)
{
lean_object* v_a_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1230_; 
v_a_1214_ = lean_ctor_get(v___x_1213_, 0);
v_isSharedCheck_1230_ = !lean_is_exclusive(v___x_1213_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1216_ = v___x_1213_;
v_isShared_1217_ = v_isSharedCheck_1230_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_a_1214_);
lean_dec(v___x_1213_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1230_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; 
v___x_1218_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_instEmptyCollectionExprDiff___closed__0));
v___x_1219_ = lean_unsigned_to_nat(0u);
v___x_1220_ = lean_array_get_size(v_a_1214_);
v___x_1221_ = lean_nat_dec_lt(v___x_1219_, v___x_1220_);
if (v___x_1221_ == 0)
{
lean_object* v___x_1223_; 
lean_dec(v_a_1214_);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v___x_1218_);
v___x_1223_ = v___x_1216_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v___x_1218_);
v___x_1223_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
return v___x_1223_;
}
}
else
{
size_t v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1228_; 
v___x_1225_ = lean_usize_of_nat(v___x_1220_);
v___x_1226_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__9(v_a_1214_, v___x_1212_, v___x_1225_, v___x_1218_);
lean_dec(v_a_1214_);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v___x_1226_);
v___x_1228_ = v___x_1216_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1226_);
v___x_1228_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
return v___x_1228_;
}
}
}
}
else
{
lean_object* v_a_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1238_; 
v_a_1231_ = lean_ctor_get(v___x_1213_, 0);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1213_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1233_ = v___x_1213_;
v_isShared_1234_ = v_isSharedCheck_1238_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_a_1231_);
lean_dec(v___x_1213_);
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
}
}
v___jp_1239_:
{
uint8_t v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1240_ = 0;
v___x_1241_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1186_, v_after_1187_, v___x_1240_);
v___x_1242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1241_);
return v___x_1242_;
}
v___jp_1243_:
{
uint8_t v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1244_ = 0;
v___x_1245_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiff_withChange(v_before_1186_, v_after_1187_, v___x_1244_);
v___x_1246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1245_);
return v___x_1246_;
}
v___jp_1249_:
{
lean_object* v___x_1252_; uint8_t v___x_1253_; 
v___x_1252_ = l_Lean_Expr_getAppFn(v_expr_1247_);
v___x_1253_ = l_Lean_Expr_isApp(v_expr_1247_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; 
v___x_1254_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___closed__0));
v___y_1202_ = v_snd_1251_;
v___y_1203_ = v_fst_1250_;
v_fst_1204_ = v___x_1252_;
v_snd_1205_ = v___x_1254_;
goto v___jp_1201_;
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1255_ = l_Lean_Expr_getAppNumArgs(v_expr_1247_);
v___x_1256_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1255_, v_expr_1247_);
lean_dec(v___x_1255_);
v___y_1202_ = v_snd_1251_;
v___y_1203_ = v_fst_1250_;
v_fst_1204_ = v___x_1252_;
v_snd_1205_ = v___x_1256_;
goto v___jp_1201_;
}
}
v___jp_1259_:
{
lean_object* v___x_1265_; 
v___x_1265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1265_, 0, v_e_u2081_1260_);
lean_ctor_set(v___x_1265_, 1, v_pos_1258_);
v_after_1187_ = v___x_1265_;
v_a_1188_ = v___y_1261_;
v_a_1189_ = v___y_1262_;
v_a_1190_ = v___y_1263_;
v_a_1191_ = v___y_1264_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___lam__0(lean_object* v_body_1383_, lean_object* v_pos_1384_, lean_object* v_body_1385_, lean_object* v_pos_1386_, lean_object* v_x_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1393_ = lean_expr_instantiate1(v_body_1383_, v_x_1387_);
v___x_1394_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1384_);
v___x_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1393_);
lean_ctor_set(v___x_1395_, 1, v___x_1394_);
v___x_1396_ = lean_expr_instantiate1(v_body_1385_, v_x_1387_);
v___x_1397_ = l_Lean_SubExpr_Pos_pushBindingBody(v_pos_1386_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1396_);
lean_ctor_set(v___x_1398_, 1, v___x_1397_);
v___x_1399_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v___x_1395_, v___x_1398_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg___boxed(lean_object* v_snd_1400_, lean_object* v_before_1401_, lean_object* v_after_1402_, lean_object* v_sz_1403_, lean_object* v_i_1404_, lean_object* v_bs_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_){
_start:
{
size_t v_sz_boxed_1411_; size_t v_i_boxed_1412_; lean_object* v_res_1413_; 
v_sz_boxed_1411_ = lean_unbox_usize(v_sz_1403_);
lean_dec(v_sz_1403_);
v_i_boxed_1412_ = lean_unbox_usize(v_i_1404_);
lean_dec(v_i_1404_);
v_res_1413_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(v_snd_1400_, v_before_1401_, v_after_1402_, v_sz_boxed_1411_, v_i_boxed_1412_, v_bs_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec_ref(v_after_1402_);
lean_dec_ref(v_before_1401_);
lean_dec_ref(v_snd_1400_);
return v_res_1413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff___boxed(lean_object* v_before_1414_, lean_object* v_after_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff(v_before_1414_, v_after_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_);
lean_dec(v_a_1419_);
lean_dec_ref(v_a_1418_);
lean_dec(v_a_1417_);
lean_dec_ref(v_a_1416_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore___boxed(lean_object* v_before_1422_, lean_object* v_after_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v_before_1422_, v_after_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_);
lean_dec(v_a_1427_);
lean_dec_ref(v_a_1426_);
lean_dec(v_a_1425_);
lean_dec_ref(v_a_1424_);
return v_res_1429_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1(lean_object* v_upperBound_1430_, lean_object* v_before_1431_, lean_object* v_inst_1432_, lean_object* v_R_1433_, lean_object* v_a_1434_, lean_object* v_b_1435_, lean_object* v_c_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___redArg(v_upperBound_1430_, v_before_1431_, v_a_1434_, v_b_1435_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1___boxed(lean_object* v_upperBound_1443_, lean_object* v_before_1444_, lean_object* v_inst_1445_, lean_object* v_R_1446_, lean_object* v_a_1447_, lean_object* v_b_1448_, lean_object* v_c_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__1(v_upperBound_1443_, v_before_1444_, v_inst_1445_, v_R_1446_, v_a_1447_, v_b_1448_, v_c_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v_upperBound_1443_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3(lean_object* v_00_u03b1_1456_, lean_object* v_msg_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___x_1463_; 
v___x_1463_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v_msg_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___boxed(lean_object* v_00_u03b1_1464_, lean_object* v_msg_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
v_res_1471_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3(v_00_u03b1_1464_, v_msg_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4(uint8_t v_b_u2082_1472_, lean_object* v_k_1473_, lean_object* v_t_1474_, lean_object* v_hl_1475_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___redArg(v_b_u2082_1472_, v_k_1473_, v_t_1474_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4___boxed(lean_object* v_b_u2082_1477_, lean_object* v_k_1478_, lean_object* v_t_1479_, lean_object* v_hl_1480_){
_start:
{
uint8_t v_b_u2082_boxed_1481_; lean_object* v_res_1482_; 
v_b_u2082_boxed_1481_ = lean_unbox(v_b_u2082_1477_);
v_res_1482_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__4(v_b_u2082_boxed_1481_, v_k_1478_, v_t_1479_, v_hl_1480_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5(lean_object* v_init_1483_, lean_object* v_t_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__5_spec__7(v_init_1483_, v_t_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8(lean_object* v_snd_1486_, lean_object* v_before_1487_, lean_object* v_after_1488_, lean_object* v_as_1489_, size_t v_sz_1490_, size_t v_i_1491_, lean_object* v_bs_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___redArg(v_snd_1486_, v_before_1487_, v_after_1488_, v_sz_1490_, v_i_1491_, v_bs_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8___boxed(lean_object* v_snd_1499_, lean_object* v_before_1500_, lean_object* v_after_1501_, lean_object* v_as_1502_, lean_object* v_sz_1503_, lean_object* v_i_1504_, lean_object* v_bs_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
size_t v_sz_boxed_1511_; size_t v_i_boxed_1512_; lean_object* v_res_1513_; 
v_sz_boxed_1511_ = lean_unbox_usize(v_sz_1503_);
lean_dec(v_sz_1503_);
v_i_boxed_1512_ = lean_unbox_usize(v_i_1504_);
lean_dec(v_i_1504_);
v_res_1513_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_spec__8(v_snd_1499_, v_before_1500_, v_after_1501_, v_as_1502_, v_sz_boxed_1511_, v_i_boxed_1512_, v_bs_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec_ref(v_as_1502_);
lean_dec_ref(v_after_1501_);
lean_dec_ref(v_before_1500_);
lean_dec_ref(v_snd_1499_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(lean_object* v_e_u2080_1514_, lean_object* v_e_u2081_1515_, uint8_t v_useAfter_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_){
_start:
{
lean_object* v___x_1522_; lean_object* v_s_u2080_1523_; lean_object* v_s_u2081_1524_; 
v___x_1522_ = l_Lean_SubExpr_Pos_root;
v_s_u2080_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_u2080_1523_, 0, v_e_u2080_1514_);
lean_ctor_set(v_s_u2080_1523_, 1, v___x_1522_);
v_s_u2081_1524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_u2081_1524_, 0, v_e_u2081_1515_);
lean_ctor_set(v_s_u2081_1524_, 1, v___x_1522_);
if (v_useAfter_1516_ == 0)
{
lean_object* v___x_1525_; 
v___x_1525_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v_s_u2081_1524_, v_s_u2080_1523_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_);
return v___x_1525_;
}
else
{
lean_object* v___x_1526_; 
v___x_1526_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore(v_s_u2080_1523_, v_s_u2081_1524_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_);
return v___x_1526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff___boxed(lean_object* v_e_u2080_1527_, lean_object* v_e_u2081_1528_, lean_object* v_useAfter_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_){
_start:
{
uint8_t v_useAfter_boxed_1535_; lean_object* v_res_1536_; 
v_useAfter_boxed_1535_ = lean_unbox(v_useAfter_1529_);
v_res_1536_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(v_e_u2080_1527_, v_e_u2081_1528_, v_useAfter_boxed_1535_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_);
lean_dec(v_a_1533_);
lean_dec_ref(v_a_1532_);
lean_dec(v_a_1531_);
lean_dec_ref(v_a_1530_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0(uint8_t v_useAfter_1537_, lean_object* v_info_1538_, uint8_t v_d_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
uint8_t v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1545_ = l___private_Lean_Widget_Diff_0__Lean_Widget_ExprDiffTag_toDiffTag(v_useAfter_1537_, v_d_1539_);
v___x_1546_ = l_Lean_Widget_SubexprInfo_withDiffTag(v___x_1545_, v_info_1538_);
v___x_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0___boxed(lean_object* v_useAfter_1548_, lean_object* v_info_1549_, lean_object* v_d_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
uint8_t v_useAfter_boxed_1556_; uint8_t v_d_boxed_1557_; lean_object* v_res_1558_; 
v_useAfter_boxed_1556_ = lean_unbox(v_useAfter_1548_);
v_d_boxed_1557_ = lean_unbox(v_d_1550_);
v_res_1558_ = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0(v_useAfter_boxed_1556_, v_info_1549_, v_d_boxed_1557_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(lean_object* v_f_1559_, lean_object* v_x_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_){
_start:
{
switch(lean_ptr_tag(v_x_1560_))
{
case 0:
{
lean_object* v_a_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1574_; 
lean_dec_ref(v_f_1559_);
v_a_1566_ = lean_ctor_get(v_x_1560_, 0);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1568_ = v_x_1560_;
v_isShared_1569_ = v_isSharedCheck_1574_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_a_1566_);
lean_dec(v_x_1560_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1574_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1571_; 
if (v_isShared_1569_ == 0)
{
v___x_1571_ = v___x_1568_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_a_1566_);
v___x_1571_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; 
v___x_1572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
return v___x_1572_;
}
}
}
case 1:
{
lean_object* v_a_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1601_; 
v_a_1575_ = lean_ctor_get(v_x_1560_, 0);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1577_ = v_x_1560_;
v_isShared_1578_ = v_isSharedCheck_1601_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_a_1575_);
lean_dec(v_x_1560_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1601_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
size_t v_sz_1579_; size_t v___x_1580_; lean_object* v___x_1581_; 
v_sz_1579_ = lean_array_size(v_a_1575_);
v___x_1580_ = ((size_t)0ULL);
v___x_1581_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(v_f_1559_, v_sz_1579_, v___x_1580_, v_a_1575_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
if (lean_ptr_tag(v___x_1581_) == 0)
{
lean_object* v_a_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1592_; 
v_a_1582_ = lean_ctor_get(v___x_1581_, 0);
v_isSharedCheck_1592_ = !lean_is_exclusive(v___x_1581_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1584_ = v___x_1581_;
v_isShared_1585_ = v_isSharedCheck_1592_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_a_1582_);
lean_dec(v___x_1581_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1592_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1587_; 
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 0, v_a_1582_);
v___x_1587_ = v___x_1577_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_a_1582_);
v___x_1587_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
lean_object* v___x_1589_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 0, v___x_1587_);
v___x_1589_ = v___x_1584_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v___x_1587_);
v___x_1589_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
return v___x_1589_;
}
}
}
}
else
{
lean_object* v_a_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1600_; 
lean_del_object(v___x_1577_);
v_a_1593_ = lean_ctor_get(v___x_1581_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v___x_1581_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1595_ = v___x_1581_;
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_a_1593_);
lean_dec(v___x_1581_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1598_; 
if (v_isShared_1596_ == 0)
{
v___x_1598_ = v___x_1595_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v_a_1593_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
}
}
case 2:
{
lean_object* v_a_1602_; lean_object* v_a_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1629_; 
v_a_1602_ = lean_ctor_get(v_x_1560_, 0);
v_a_1603_ = lean_ctor_get(v_x_1560_, 1);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_x_1560_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1605_ = v_x_1560_;
v_isShared_1606_ = v_isSharedCheck_1629_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_a_1603_);
lean_inc(v_a_1602_);
lean_dec(v_x_1560_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1629_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1607_; 
lean_inc_ref(v_f_1559_);
lean_inc(v___y_1564_);
lean_inc_ref(v___y_1563_);
lean_inc(v___y_1562_);
lean_inc_ref(v___y_1561_);
v___x_1607_ = lean_apply_6(v_f_1559_, v_a_1602_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, lean_box(0));
if (lean_ptr_tag(v___x_1607_) == 0)
{
lean_object* v_a_1608_; lean_object* v___x_1609_; 
v_a_1608_ = lean_ctor_get(v___x_1607_, 0);
lean_inc(v_a_1608_);
lean_dec_ref_known(v___x_1607_, 1);
v___x_1609_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1559_, v_a_1603_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
if (lean_ptr_tag(v___x_1609_) == 0)
{
lean_object* v_a_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1620_; 
v_a_1610_ = lean_ctor_get(v___x_1609_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1609_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1612_ = v___x_1609_;
v_isShared_1613_ = v_isSharedCheck_1620_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_a_1610_);
lean_dec(v___x_1609_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1620_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1606_ == 0)
{
lean_ctor_set(v___x_1605_, 1, v_a_1610_);
lean_ctor_set(v___x_1605_, 0, v_a_1608_);
v___x_1615_ = v___x_1605_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v_a_1608_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v_a_1610_);
v___x_1615_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1617_; 
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 0, v___x_1615_);
v___x_1617_ = v___x_1612_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1615_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
}
}
else
{
lean_dec(v_a_1608_);
lean_del_object(v___x_1605_);
return v___x_1609_;
}
}
else
{
lean_object* v_a_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1628_; 
lean_del_object(v___x_1605_);
lean_dec_ref(v_a_1603_);
lean_dec_ref(v_f_1559_);
v_a_1621_ = lean_ctor_get(v___x_1607_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1607_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1623_ = v___x_1607_;
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_a_1621_);
lean_dec(v___x_1607_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v___x_1626_; 
if (v_isShared_1624_ == 0)
{
v___x_1626_ = v___x_1623_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_a_1621_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(lean_object* v_f_1630_, size_t v_sz_1631_, size_t v_i_1632_, lean_object* v_bs_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
uint8_t v___x_1639_; 
v___x_1639_ = lean_usize_dec_lt(v_i_1632_, v_sz_1631_);
if (v___x_1639_ == 0)
{
lean_object* v___x_1640_; 
lean_dec_ref(v_f_1630_);
v___x_1640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1640_, 0, v_bs_1633_);
return v___x_1640_;
}
else
{
lean_object* v_v_1641_; lean_object* v___x_1642_; lean_object* v_bs_x27_1643_; lean_object* v___x_1644_; 
v_v_1641_ = lean_array_uget(v_bs_1633_, v_i_1632_);
v___x_1642_ = lean_unsigned_to_nat(0u);
v_bs_x27_1643_ = lean_array_uset(v_bs_1633_, v_i_1632_, v___x_1642_);
lean_inc_ref(v_f_1630_);
v___x_1644_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1630_, v_v_1641_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_);
if (lean_ptr_tag(v___x_1644_) == 0)
{
lean_object* v_a_1645_; size_t v___x_1646_; size_t v___x_1647_; lean_object* v___x_1648_; 
v_a_1645_ = lean_ctor_get(v___x_1644_, 0);
lean_inc(v_a_1645_);
lean_dec_ref_known(v___x_1644_, 1);
v___x_1646_ = ((size_t)1ULL);
v___x_1647_ = lean_usize_add(v_i_1632_, v___x_1646_);
v___x_1648_ = lean_array_uset(v_bs_x27_1643_, v_i_1632_, v_a_1645_);
v_i_1632_ = v___x_1647_;
v_bs_1633_ = v___x_1648_;
goto _start;
}
else
{
lean_object* v_a_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1657_; 
lean_dec_ref(v_bs_x27_1643_);
lean_dec_ref(v_f_1630_);
v_a_1650_ = lean_ctor_get(v___x_1644_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1644_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1652_ = v___x_1644_;
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_a_1650_);
lean_dec(v___x_1644_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1655_; 
if (v_isShared_1653_ == 0)
{
v___x_1655_ = v___x_1652_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_a_1650_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_1658_, lean_object* v_sz_1659_, lean_object* v_i_1660_, lean_object* v_bs_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
size_t v_sz_boxed_1667_; size_t v_i_boxed_1668_; lean_object* v_res_1669_; 
v_sz_boxed_1667_ = lean_unbox_usize(v_sz_1659_);
lean_dec(v_sz_1659_);
v_i_boxed_1668_ = lean_unbox_usize(v_i_1660_);
lean_dec(v_i_1660_);
v_res_1669_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(v_f_1658_, v_sz_boxed_1667_, v_i_boxed_1668_, v_bs_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_);
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg___boxed(lean_object* v_f_1670_, lean_object* v_x_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1670_, v_x_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(lean_object* v_t_1678_, lean_object* v_k_1679_){
_start:
{
if (!lean_is_scalar(v_t_1678_))
{
lean_object* v_k_1680_; lean_object* v_v_1681_; lean_object* v_l_1682_; lean_object* v_r_1683_; uint8_t v___x_1684_; 
v_k_1680_ = lean_ctor_get(v_t_1678_, 1);
v_v_1681_ = lean_ctor_get(v_t_1678_, 2);
v_l_1682_ = lean_ctor_get(v_t_1678_, 3);
v_r_1683_ = lean_ctor_get(v_t_1678_, 4);
v___x_1684_ = lean_nat_dec_lt(v_k_1679_, v_k_1680_);
if (v___x_1684_ == 0)
{
uint8_t v___x_1685_; 
v___x_1685_ = lean_nat_dec_eq(v_k_1679_, v_k_1680_);
if (v___x_1685_ == 0)
{
v_t_1678_ = v_r_1683_;
goto _start;
}
else
{
lean_object* v___x_1687_; 
lean_inc(v_v_1681_);
v___x_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1687_, 0, v_v_1681_);
return v___x_1687_;
}
}
else
{
v_t_1678_ = v_l_1682_;
goto _start;
}
}
else
{
lean_object* v___x_1689_; 
v___x_1689_ = lean_box(0);
return v___x_1689_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg___boxed(lean_object* v_t_1690_, lean_object* v_k_1691_){
_start:
{
lean_object* v_res_1692_; 
v_res_1692_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(v_t_1690_, v_k_1691_);
lean_dec(v_k_1691_);
lean_dec(v_t_1690_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0(lean_object* v_pm_1693_, lean_object* v_merger_1694_, lean_object* v_info_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_){
_start:
{
lean_object* v_subexprPos_1701_; lean_object* v___x_1702_; 
v_subexprPos_1701_ = lean_ctor_get(v_info_1695_, 1);
v___x_1702_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(v_pm_1693_, v_subexprPos_1701_);
if (!lean_is_scalar(v___x_1702_))
{
lean_object* v_val_1704_; lean_object* v___x_1705_; 
v_val_1704_ = lean_ctor_get(v___x_1702_, 0);
lean_inc(v_val_1704_);
lean_dec_ref_known(v___x_1702_, 1);
lean_inc(v___y_1699_);
lean_inc_ref(v___y_1698_);
lean_inc(v___y_1697_);
lean_inc_ref(v___y_1696_);
v___x_1705_ = lean_apply_7(v_merger_1694_, v_info_1695_, v_val_1704_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, lean_box(0));
return v___x_1705_;
}
else
{
lean_object* v___x_1703_; 
lean_dec_ref(v_merger_1694_);
v___x_1703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1703_, 0, v_info_1695_);
return v___x_1703_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0___boxed(lean_object* v_pm_1706_, lean_object* v_merger_1707_, lean_object* v_info_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_){
_start:
{
lean_object* v_res_1714_; 
v_res_1714_ = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0(v_pm_1706_, v_merger_1707_, v_info_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
lean_dec(v_pm_1706_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(lean_object* v_merger_1715_, lean_object* v_pm_1716_, lean_object* v_tt_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
if (!lean_is_scalar(v_pm_1716_))
{
lean_object* v___f_1723_; lean_object* v___x_1724_; 
v___f_1723_ = lean_alloc_closure((void*)(l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1723_, 0, v_pm_1716_);
lean_closure_set(v___f_1723_, 1, v_merger_1715_);
v___x_1724_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v___f_1723_, v_tt_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
return v___x_1724_;
}
else
{
lean_object* v___x_1725_; 
lean_dec_ref(v_merger_1715_);
v___x_1725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_tt_1717_);
return v___x_1725_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg___boxed(lean_object* v_merger_1726_, lean_object* v_pm_1727_, lean_object* v_tt_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v_merger_1726_, v_pm_1727_, v_tt_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(uint8_t v_useAfter_1735_, lean_object* v_diff_1736_, lean_object* v_info_u2081_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_){
_start:
{
lean_object* v___x_1743_; lean_object* v___f_1744_; 
v___x_1743_ = lean_box(v_useAfter_1735_);
v___f_1744_ = lean_alloc_closure((void*)(l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1744_, 0, v___x_1743_);
if (v_useAfter_1735_ == 0)
{
lean_object* v_changesBefore_1745_; lean_object* v___x_1746_; 
v_changesBefore_1745_ = lean_ctor_get(v_diff_1736_, 0);
lean_inc(v_changesBefore_1745_);
lean_dec_ref(v_diff_1736_);
v___x_1746_ = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v___f_1744_, v_changesBefore_1745_, v_info_u2081_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_);
return v___x_1746_;
}
else
{
lean_object* v_changesAfter_1747_; lean_object* v___x_1748_; 
v_changesAfter_1747_ = lean_ctor_get(v_diff_1736_, 1);
lean_inc(v_changesAfter_1747_);
lean_dec_ref(v_diff_1736_);
v___x_1748_ = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v___f_1744_, v_changesAfter_1747_, v_info_u2081_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_);
return v___x_1748_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags___boxed(lean_object* v_useAfter_1749_, lean_object* v_diff_1750_, lean_object* v_info_u2081_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_){
_start:
{
uint8_t v_useAfter_boxed_1757_; lean_object* v_res_1758_; 
v_useAfter_boxed_1757_ = lean_unbox(v_useAfter_1749_);
v_res_1758_ = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(v_useAfter_boxed_1757_, v_diff_1750_, v_info_u2081_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_);
lean_dec(v_a_1755_);
lean_dec_ref(v_a_1754_);
lean_dec(v_a_1753_);
lean_dec_ref(v_a_1752_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0(lean_object* v_00_u03b1_1759_, lean_object* v_merger_1760_, lean_object* v_pm_1761_, lean_object* v_tt_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_){
_start:
{
lean_object* v___x_1768_; 
v___x_1768_ = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___redArg(v_merger_1760_, v_pm_1761_, v_tt_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0___boxed(lean_object* v_00_u03b1_1769_, lean_object* v_merger_1770_, lean_object* v_pm_1771_, lean_object* v_tt_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0(v_00_u03b1_1769_, v_merger_1770_, v_pm_1771_, v_tt_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0(lean_object* v_00_u03b4_1779_, lean_object* v_t_1780_, lean_object* v_k_1781_){
_start:
{
lean_object* v___x_1782_; 
v___x_1782_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___redArg(v_t_1780_, v_k_1781_);
return v___x_1782_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0___boxed(lean_object* v_00_u03b4_1783_, lean_object* v_t_1784_, lean_object* v_k_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__0(v_00_u03b4_1783_, v_t_1784_, v_k_1785_);
lean_dec(v_k_1785_);
lean_dec(v_t_1784_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1(lean_object* v_00_u03b1_1787_, lean_object* v_00_u03b2_1788_, lean_object* v_f_1789_, lean_object* v_x_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
lean_object* v___x_1796_; 
v___x_1796_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___redArg(v_f_1789_, v_x_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1797_, lean_object* v_00_u03b2_1798_, lean_object* v_f_1799_, lean_object* v_x_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1(v_00_u03b1_1797_, v_00_u03b2_1798_, v_f_1799_, v_x_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
lean_dec(v___y_1804_);
lean_dec_ref(v___y_1803_);
lean_dec(v___y_1802_);
lean_dec_ref(v___y_1801_);
return v_res_1806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1807_, lean_object* v_00_u03b2_1808_, lean_object* v_f_1809_, size_t v_sz_1810_, size_t v_i_1811_, lean_object* v_bs_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___redArg(v_f_1809_, v_sz_1810_, v_i_1811_, v_bs_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1819_, lean_object* v_00_u03b2_1820_, lean_object* v_f_1821_, lean_object* v_sz_1822_, lean_object* v_i_1823_, lean_object* v_bs_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_){
_start:
{
size_t v_sz_boxed_1830_; size_t v_i_boxed_1831_; lean_object* v_res_1832_; 
v_sz_boxed_1830_ = lean_unbox_usize(v_sz_1822_);
lean_dec(v_sz_1822_);
v_i_boxed_1831_ = lean_unbox_usize(v_i_1823_);
lean_dec(v_i_1823_);
v_res_1832_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_CodeWithInfos_mergePosMap___at___00__private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags_spec__0_spec__1_spec__2(v_00_u03b1_1819_, v_00_u03b2_1820_, v_f_1821_, v_sz_boxed_1830_, v_i_boxed_1831_, v_bs_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
lean_dec(v___y_1826_);
lean_dec_ref(v___y_1825_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(lean_object* v_e_1833_, lean_object* v___y_1834_){
_start:
{
uint8_t v___x_1836_; 
v___x_1836_ = l_Lean_Expr_hasMVar(v_e_1833_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; 
v___x_1837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1837_, 0, v_e_1833_);
return v___x_1837_;
}
else
{
lean_object* v___x_1838_; lean_object* v_mctx_1839_; lean_object* v___x_1840_; lean_object* v_fst_1841_; lean_object* v_snd_1842_; lean_object* v___x_1843_; lean_object* v_cache_1844_; lean_object* v_zetaDeltaFVarIds_1845_; lean_object* v_postponed_1846_; lean_object* v_diag_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1856_; 
v___x_1838_ = lean_st_ref_get(v___y_1834_);
v_mctx_1839_ = lean_ctor_get(v___x_1838_, 0);
lean_inc_ref(v_mctx_1839_);
lean_dec(v___x_1838_);
v___x_1840_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1833_, v_mctx_1839_);
v_fst_1841_ = lean_ctor_get(v___x_1840_, 0);
lean_inc(v_fst_1841_);
v_snd_1842_ = lean_ctor_get(v___x_1840_, 1);
lean_inc(v_snd_1842_);
lean_dec_ref(v___x_1840_);
v___x_1843_ = lean_st_ref_take(v___y_1834_);
v_cache_1844_ = lean_ctor_get(v___x_1843_, 1);
v_zetaDeltaFVarIds_1845_ = lean_ctor_get(v___x_1843_, 2);
v_postponed_1846_ = lean_ctor_get(v___x_1843_, 3);
v_diag_1847_ = lean_ctor_get(v___x_1843_, 4);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1856_ == 0)
{
lean_object* v_unused_1857_; 
v_unused_1857_ = lean_ctor_get(v___x_1843_, 0);
lean_dec(v_unused_1857_);
v___x_1849_ = v___x_1843_;
v_isShared_1850_ = v_isSharedCheck_1856_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_diag_1847_);
lean_inc(v_postponed_1846_);
lean_inc(v_zetaDeltaFVarIds_1845_);
lean_inc(v_cache_1844_);
lean_dec(v___x_1843_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1856_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 0, v_snd_1842_);
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_snd_1842_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v_cache_1844_);
lean_ctor_set(v_reuseFailAlloc_1855_, 2, v_zetaDeltaFVarIds_1845_);
lean_ctor_set(v_reuseFailAlloc_1855_, 3, v_postponed_1846_);
lean_ctor_set(v_reuseFailAlloc_1855_, 4, v_diag_1847_);
v___x_1852_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = lean_st_ref_put(v___y_1834_, v___x_1852_);
v___x_1854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1854_, 0, v_fst_1841_);
return v___x_1854_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg___boxed(lean_object* v_e_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_e_1858_, v___y_1859_);
lean_dec(v___y_1859_);
return v_res_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0(lean_object* v_e_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_e_1862_, v___y_1864_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___boxed(lean_object* v_e_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0(v_e_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
return v_res_1875_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1877_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__0));
v___x_1878_ = l_Lean_stringToMessageData(v___x_1877_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(uint8_t v_useAfter_1879_, lean_object* v_t_u2080_1880_, lean_object* v_h_u2081_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_){
_start:
{
lean_object* v_names_1887_; lean_object* v_fvarIds_1888_; lean_object* v_type_1889_; lean_object* v_val_x3f_1890_; lean_object* v_isInstance_x3f_1891_; lean_object* v_isType_x3f_1892_; lean_object* v_isInserted_x3f_1893_; lean_object* v_isRemoved_x3f_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1947_; 
v_names_1887_ = lean_ctor_get(v_h_u2081_1881_, 0);
v_fvarIds_1888_ = lean_ctor_get(v_h_u2081_1881_, 1);
v_type_1889_ = lean_ctor_get(v_h_u2081_1881_, 2);
v_val_x3f_1890_ = lean_ctor_get(v_h_u2081_1881_, 3);
v_isInstance_x3f_1891_ = lean_ctor_get(v_h_u2081_1881_, 4);
v_isType_x3f_1892_ = lean_ctor_get(v_h_u2081_1881_, 5);
v_isInserted_x3f_1893_ = lean_ctor_get(v_h_u2081_1881_, 6);
v_isRemoved_x3f_1894_ = lean_ctor_get(v_h_u2081_1881_, 7);
v_isSharedCheck_1947_ = !lean_is_exclusive(v_h_u2081_1881_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1896_ = v_h_u2081_1881_;
v_isShared_1897_ = v_isSharedCheck_1947_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_isRemoved_x3f_1894_);
lean_inc(v_isInserted_x3f_1893_);
lean_inc(v_isType_x3f_1892_);
lean_inc(v_isInstance_x3f_1891_);
lean_inc(v_val_x3f_1890_);
lean_inc(v_type_1889_);
lean_inc(v_fvarIds_1888_);
lean_inc(v_names_1887_);
lean_dec(v_h_u2081_1881_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1947_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; uint8_t v___x_1900_; 
v___x_1898_ = lean_unsigned_to_nat(0u);
v___x_1899_ = lean_array_get_size(v_fvarIds_1888_);
v___x_1900_ = lean_nat_dec_lt(v___x_1898_, v___x_1899_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
lean_del_object(v___x_1896_);
lean_dec(v_isRemoved_x3f_1894_);
lean_dec(v_isInserted_x3f_1893_);
lean_dec(v_isType_x3f_1892_);
lean_dec(v_isInstance_x3f_1891_);
lean_dec(v_val_x3f_1890_);
lean_dec_ref(v_type_1889_);
lean_dec_ref(v_fvarIds_1888_);
lean_dec_ref(v_names_1887_);
lean_dec_ref(v_t_u2080_1880_);
v___x_1901_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___closed__1);
v___x_1902_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_1901_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
return v___x_1902_;
}
else
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; 
v___x_1903_ = lean_array_fget_borrowed(v_fvarIds_1888_, v___x_1898_);
lean_inc(v___x_1903_);
v___x_1904_ = l_Lean_Expr_fvar___override(v___x_1903_);
v___x_1905_ = lean_infer_type(v___x_1904_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
if (lean_ptr_tag(v___x_1905_) == 0)
{
lean_object* v_a_1906_; lean_object* v___x_1907_; lean_object* v_a_1908_; lean_object* v___x_1909_; 
v_a_1906_ = lean_ctor_get(v___x_1905_, 0);
lean_inc(v_a_1906_);
lean_dec_ref_known(v___x_1905_, 1);
v___x_1907_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_a_1906_, v_a_1883_);
v_a_1908_ = lean_ctor_get(v___x_1907_, 0);
lean_inc(v_a_1908_);
lean_dec_ref(v___x_1907_);
v___x_1909_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(v_t_u2080_1880_, v_a_1908_, v_useAfter_1879_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
if (lean_ptr_tag(v___x_1909_) == 0)
{
lean_object* v_a_1910_; lean_object* v___x_1911_; 
v_a_1910_ = lean_ctor_get(v___x_1909_, 0);
lean_inc(v_a_1910_);
lean_dec_ref_known(v___x_1909_, 1);
v___x_1911_ = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(v_useAfter_1879_, v_a_1910_, v_type_1889_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
if (lean_ptr_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1922_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1922_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1922_ == 0)
{
v___x_1914_ = v___x_1911_;
v_isShared_1915_ = v_isSharedCheck_1922_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_a_1912_);
lean_dec(v___x_1911_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1922_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1917_; 
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 2, v_a_1912_);
v___x_1917_ = v___x_1896_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_names_1887_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v_fvarIds_1888_);
lean_ctor_set(v_reuseFailAlloc_1921_, 2, v_a_1912_);
lean_ctor_set(v_reuseFailAlloc_1921_, 3, v_val_x3f_1890_);
lean_ctor_set(v_reuseFailAlloc_1921_, 4, v_isInstance_x3f_1891_);
lean_ctor_set(v_reuseFailAlloc_1921_, 5, v_isType_x3f_1892_);
lean_ctor_set(v_reuseFailAlloc_1921_, 6, v_isInserted_x3f_1893_);
lean_ctor_set(v_reuseFailAlloc_1921_, 7, v_isRemoved_x3f_1894_);
v___x_1917_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1919_; 
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1917_);
v___x_1919_ = v___x_1914_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1917_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
}
else
{
lean_object* v_a_1923_; lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1930_; 
lean_del_object(v___x_1896_);
lean_dec(v_isRemoved_x3f_1894_);
lean_dec(v_isInserted_x3f_1893_);
lean_dec(v_isType_x3f_1892_);
lean_dec(v_isInstance_x3f_1891_);
lean_dec(v_val_x3f_1890_);
lean_dec_ref(v_fvarIds_1888_);
lean_dec_ref(v_names_1887_);
v_a_1923_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1930_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1930_ == 0)
{
v___x_1925_ = v___x_1911_;
v_isShared_1926_ = v_isSharedCheck_1930_;
goto v_resetjp_1924_;
}
else
{
lean_inc(v_a_1923_);
lean_dec(v___x_1911_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1930_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
lean_object* v___x_1928_; 
if (v_isShared_1926_ == 0)
{
v___x_1928_ = v___x_1925_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v_a_1923_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
}
else
{
lean_object* v_a_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1938_; 
lean_del_object(v___x_1896_);
lean_dec(v_isRemoved_x3f_1894_);
lean_dec(v_isInserted_x3f_1893_);
lean_dec(v_isType_x3f_1892_);
lean_dec(v_isInstance_x3f_1891_);
lean_dec(v_val_x3f_1890_);
lean_dec_ref(v_type_1889_);
lean_dec_ref(v_fvarIds_1888_);
lean_dec_ref(v_names_1887_);
v_a_1931_ = lean_ctor_get(v___x_1909_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___x_1909_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1933_ = v___x_1909_;
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_a_1931_);
lean_dec(v___x_1909_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1938_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___x_1936_; 
if (v_isShared_1934_ == 0)
{
v___x_1936_ = v___x_1933_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_a_1931_);
v___x_1936_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
return v___x_1936_;
}
}
}
}
else
{
lean_object* v_a_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1946_; 
lean_del_object(v___x_1896_);
lean_dec(v_isRemoved_x3f_1894_);
lean_dec(v_isInserted_x3f_1893_);
lean_dec(v_isType_x3f_1892_);
lean_dec(v_isInstance_x3f_1891_);
lean_dec(v_val_x3f_1890_);
lean_dec_ref(v_type_1889_);
lean_dec_ref(v_fvarIds_1888_);
lean_dec_ref(v_names_1887_);
lean_dec_ref(v_t_u2080_1880_);
v_a_1939_ = lean_ctor_get(v___x_1905_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v___x_1905_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1941_ = v___x_1905_;
v_isShared_1942_ = v_isSharedCheck_1946_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_a_1939_);
lean_dec(v___x_1905_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1946_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1944_; 
if (v_isShared_1942_ == 0)
{
v___x_1944_ = v___x_1941_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_a_1939_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff___boxed(lean_object* v_useAfter_1948_, lean_object* v_t_u2080_1949_, lean_object* v_h_u2081_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_){
_start:
{
uint8_t v_useAfter_boxed_1956_; lean_object* v_res_1957_; 
v_useAfter_boxed_1956_ = lean_unbox(v_useAfter_1948_);
v_res_1957_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(v_useAfter_boxed_1956_, v_t_u2080_1949_, v_h_u2081_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
lean_dec(v_a_1954_);
lean_dec_ref(v_a_1953_);
lean_dec(v_a_1952_);
lean_dec_ref(v_a_1951_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(lean_object* v_ctx_u2080_1961_, uint8_t v_useAfter_1962_, lean_object* v_h_u2081_1963_, lean_object* v___x_1964_, lean_object* v___x_1965_, lean_object* v_as_1966_, size_t v_sz_1967_, size_t v_i_1968_, lean_object* v_b_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
uint8_t v___x_1975_; 
v___x_1975_ = lean_usize_dec_lt(v_i_1968_, v_sz_1967_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; 
lean_dec_ref(v___x_1965_);
lean_dec_ref(v___x_1964_);
lean_dec_ref(v_h_u2081_1963_);
v___x_1976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1976_, 0, v_b_1969_);
return v___x_1976_;
}
else
{
lean_object* v_a_1977_; lean_object* v_fst_1978_; lean_object* v_snd_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2075_; 
lean_dec_ref(v_b_1969_);
v_a_1977_ = lean_array_uget(v_as_1966_, v_i_1968_);
v_fst_1978_ = lean_ctor_get(v_a_1977_, 0);
v_snd_1979_ = lean_ctor_get(v_a_1977_, 1);
v_isSharedCheck_2075_ = !lean_is_exclusive(v_a_1977_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_1981_ = v_a_1977_;
v_isShared_1982_ = v_isSharedCheck_2075_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_snd_1979_);
lean_inc(v_fst_1978_);
lean_dec(v_a_1977_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2075_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1983_ = lean_box(0);
v___x_1984_ = l_Lean_LocalContext_contains(v_ctx_u2080_1961_, v_snd_1979_);
lean_dec(v_snd_1979_);
if (v___x_1984_ == 0)
{
lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1985_ = lean_box(0);
v___x_1986_ = l_Lean_Name_str___override(v___x_1985_, v_fst_1978_);
v___x_1987_ = l_Lean_LocalContext_findFromUserName_x3f(v_ctx_u2080_1961_, v___x_1986_);
lean_dec(v___x_1986_);
if (lean_obj_tag(v___x_1987_) == 1)
{
lean_object* v_val_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2026_; 
lean_dec_ref(v___x_1965_);
lean_dec_ref(v___x_1964_);
v_val_1988_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2026_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2026_ == 0)
{
v___x_1990_ = v___x_1987_;
v_isShared_1991_ = v_isSharedCheck_2026_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_val_1988_);
lean_dec(v___x_1987_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2026_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___x_1992_ = l_Lean_LocalDecl_type(v_val_1988_);
lean_dec(v_val_1988_);
v___x_1993_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v___x_1992_, v___y_1971_);
if (lean_ptr_tag(v___x_1993_) == 0)
{
lean_object* v_a_1994_; lean_object* v___x_1995_; 
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_a_1994_);
lean_dec_ref_known(v___x_1993_, 1);
v___x_1995_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff(v_useAfter_1962_, v_a_1994_, v_h_u2081_1963_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_);
if (lean_ptr_tag(v___x_1995_) == 0)
{
lean_object* v_a_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2009_; 
v_a_1996_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_1998_ = v___x_1995_;
v_isShared_1999_ = v_isSharedCheck_2009_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_a_1996_);
lean_dec(v___x_1995_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2009_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v_a_1996_);
v___x_2001_ = v___x_1990_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_a_1996_);
v___x_2001_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
lean_object* v___x_2003_; 
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 1, v___x_1983_);
lean_ctor_set(v___x_1981_, 0, v___x_2001_);
v___x_2003_ = v___x_1981_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v___x_2001_);
lean_ctor_set(v_reuseFailAlloc_2007_, 1, v___x_1983_);
v___x_2003_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
lean_object* v___x_2005_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 0, v___x_2003_);
v___x_2005_ = v___x_1998_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v___x_2003_);
v___x_2005_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
return v___x_2005_;
}
}
}
}
}
else
{
lean_object* v_a_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2017_; 
lean_del_object(v___x_1990_);
lean_del_object(v___x_1981_);
v_a_2010_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2012_ = v___x_1995_;
v_isShared_2013_ = v_isSharedCheck_2017_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_a_2010_);
lean_dec(v___x_1995_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2017_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___x_2015_; 
if (v_isShared_2013_ == 0)
{
v___x_2015_ = v___x_2012_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_a_2010_);
v___x_2015_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
return v___x_2015_;
}
}
}
}
else
{
lean_object* v_a_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2025_; 
lean_del_object(v___x_1990_);
lean_del_object(v___x_1981_);
lean_dec_ref(v_h_u2081_1963_);
v_a_2018_ = lean_ctor_get(v___x_1993_, 0);
v_isSharedCheck_2025_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2020_ = v___x_1993_;
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_dec(v___x_1993_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2023_; 
if (v_isShared_2021_ == 0)
{
v___x_2023_ = v___x_2020_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_a_2018_);
v___x_2023_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
return v___x_2023_;
}
}
}
}
}
else
{
lean_dec(v___x_1987_);
if (v_useAfter_1962_ == 0)
{
lean_object* v_type_2027_; lean_object* v_val_x3f_2028_; lean_object* v_isInstance_x3f_2029_; lean_object* v_isType_x3f_2030_; lean_object* v_isInserted_x3f_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2045_; 
v_type_2027_ = lean_ctor_get(v_h_u2081_1963_, 2);
v_val_x3f_2028_ = lean_ctor_get(v_h_u2081_1963_, 3);
v_isInstance_x3f_2029_ = lean_ctor_get(v_h_u2081_1963_, 4);
v_isType_x3f_2030_ = lean_ctor_get(v_h_u2081_1963_, 5);
v_isInserted_x3f_2031_ = lean_ctor_get(v_h_u2081_1963_, 6);
v_isSharedCheck_2045_ = !lean_is_exclusive(v_h_u2081_1963_);
if (v_isSharedCheck_2045_ == 0)
{
lean_object* v_unused_2046_; lean_object* v_unused_2047_; lean_object* v_unused_2048_; 
v_unused_2046_ = lean_ctor_get(v_h_u2081_1963_, 7);
lean_dec(v_unused_2046_);
v_unused_2047_ = lean_ctor_get(v_h_u2081_1963_, 1);
lean_dec(v_unused_2047_);
v_unused_2048_ = lean_ctor_get(v_h_u2081_1963_, 0);
lean_dec(v_unused_2048_);
v___x_2033_ = v_h_u2081_1963_;
v_isShared_2034_ = v_isSharedCheck_2045_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_isInserted_x3f_2031_);
lean_inc(v_isType_x3f_2030_);
lean_inc(v_isInstance_x3f_2029_);
lean_inc(v_val_x3f_2028_);
lean_inc(v_type_2027_);
lean_dec(v_h_u2081_1963_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2045_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2038_; 
v___x_2035_ = lean_box(v___x_1975_);
v___x_2036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2035_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 7, v___x_2036_);
lean_ctor_set(v___x_2033_, 1, v___x_1965_);
lean_ctor_set(v___x_2033_, 0, v___x_1964_);
v___x_2038_ = v___x_2033_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_2044_, 2, v_type_2027_);
lean_ctor_set(v_reuseFailAlloc_2044_, 3, v_val_x3f_2028_);
lean_ctor_set(v_reuseFailAlloc_2044_, 4, v_isInstance_x3f_2029_);
lean_ctor_set(v_reuseFailAlloc_2044_, 5, v_isType_x3f_2030_);
lean_ctor_set(v_reuseFailAlloc_2044_, 6, v_isInserted_x3f_2031_);
lean_ctor_set(v_reuseFailAlloc_2044_, 7, v___x_2036_);
v___x_2038_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
lean_object* v___x_2039_; lean_object* v___x_2041_; 
v___x_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2038_);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 1, v___x_1983_);
lean_ctor_set(v___x_1981_, 0, v___x_2039_);
v___x_2041_ = v___x_1981_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v___x_2039_);
lean_ctor_set(v_reuseFailAlloc_2043_, 1, v___x_1983_);
v___x_2041_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
lean_object* v___x_2042_; 
v___x_2042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2041_);
return v___x_2042_;
}
}
}
}
else
{
lean_object* v_type_2049_; lean_object* v_val_x3f_2050_; lean_object* v_isInstance_x3f_2051_; lean_object* v_isType_x3f_2052_; lean_object* v_isRemoved_x3f_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2067_; 
v_type_2049_ = lean_ctor_get(v_h_u2081_1963_, 2);
v_val_x3f_2050_ = lean_ctor_get(v_h_u2081_1963_, 3);
v_isInstance_x3f_2051_ = lean_ctor_get(v_h_u2081_1963_, 4);
v_isType_x3f_2052_ = lean_ctor_get(v_h_u2081_1963_, 5);
v_isRemoved_x3f_2053_ = lean_ctor_get(v_h_u2081_1963_, 7);
v_isSharedCheck_2067_ = !lean_is_exclusive(v_h_u2081_1963_);
if (v_isSharedCheck_2067_ == 0)
{
lean_object* v_unused_2068_; lean_object* v_unused_2069_; lean_object* v_unused_2070_; 
v_unused_2068_ = lean_ctor_get(v_h_u2081_1963_, 6);
lean_dec(v_unused_2068_);
v_unused_2069_ = lean_ctor_get(v_h_u2081_1963_, 1);
lean_dec(v_unused_2069_);
v_unused_2070_ = lean_ctor_get(v_h_u2081_1963_, 0);
lean_dec(v_unused_2070_);
v___x_2055_ = v_h_u2081_1963_;
v_isShared_2056_ = v_isSharedCheck_2067_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_isRemoved_x3f_2053_);
lean_inc(v_isType_x3f_2052_);
lean_inc(v_isInstance_x3f_2051_);
lean_inc(v_val_x3f_2050_);
lean_inc(v_type_2049_);
lean_dec(v_h_u2081_1963_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2067_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2060_; 
v___x_2057_ = lean_box(v___x_1975_);
v___x_2058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2057_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 6, v___x_2058_);
lean_ctor_set(v___x_2055_, 1, v___x_1965_);
lean_ctor_set(v___x_2055_, 0, v___x_1964_);
v___x_2060_ = v___x_2055_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_2066_, 2, v_type_2049_);
lean_ctor_set(v_reuseFailAlloc_2066_, 3, v_val_x3f_2050_);
lean_ctor_set(v_reuseFailAlloc_2066_, 4, v_isInstance_x3f_2051_);
lean_ctor_set(v_reuseFailAlloc_2066_, 5, v_isType_x3f_2052_);
lean_ctor_set(v_reuseFailAlloc_2066_, 6, v___x_2058_);
lean_ctor_set(v_reuseFailAlloc_2066_, 7, v_isRemoved_x3f_2053_);
v___x_2060_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
lean_object* v___x_2061_; lean_object* v___x_2063_; 
v___x_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 1, v___x_1983_);
lean_ctor_set(v___x_1981_, 0, v___x_2061_);
v___x_2063_ = v___x_1981_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v___x_1983_);
v___x_2063_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
lean_object* v___x_2064_; 
v___x_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
return v___x_2064_;
}
}
}
}
}
}
else
{
lean_object* v___x_2071_; size_t v___x_2072_; size_t v___x_2073_; 
lean_del_object(v___x_1981_);
lean_dec(v_fst_1978_);
v___x_2071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0));
v___x_2072_ = ((size_t)1ULL);
v___x_2073_ = lean_usize_add(v_i_1968_, v___x_2072_);
v_i_1968_ = v___x_2073_;
v_b_1969_ = v___x_2071_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___boxed(lean_object* v_ctx_u2080_2076_, lean_object* v_useAfter_2077_, lean_object* v_h_u2081_2078_, lean_object* v___x_2079_, lean_object* v___x_2080_, lean_object* v_as_2081_, lean_object* v_sz_2082_, lean_object* v_i_2083_, lean_object* v_b_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
uint8_t v_useAfter_boxed_2090_; size_t v_sz_boxed_2091_; size_t v_i_boxed_2092_; lean_object* v_res_2093_; 
v_useAfter_boxed_2090_ = lean_unbox(v_useAfter_2077_);
v_sz_boxed_2091_ = lean_unbox_usize(v_sz_2082_);
lean_dec(v_sz_2082_);
v_i_boxed_2092_ = lean_unbox_usize(v_i_2083_);
lean_dec(v_i_2083_);
v_res_2093_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(v_ctx_u2080_2076_, v_useAfter_boxed_2090_, v_h_u2081_2078_, v___x_2079_, v___x_2080_, v_as_2081_, v_sz_boxed_2091_, v_i_boxed_2092_, v_b_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec_ref(v_as_2081_);
lean_dec_ref(v_ctx_u2080_2076_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(uint8_t v_useAfter_2094_, lean_object* v_ctx_u2080_2095_, lean_object* v_h_u2081_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_){
_start:
{
lean_object* v_names_2102_; lean_object* v_fvarIds_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; size_t v_sz_2106_; size_t v___x_2107_; lean_object* v___x_2108_; 
v_names_2102_ = lean_ctor_get(v_h_u2081_2096_, 0);
v_fvarIds_2103_ = lean_ctor_get(v_h_u2081_2096_, 1);
v___x_2104_ = l_Array_zip___redArg(v_names_2102_, v_fvarIds_2103_);
v___x_2105_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0___closed__0));
v_sz_2106_ = lean_array_size(v___x_2104_);
v___x_2107_ = ((size_t)0ULL);
lean_inc_ref(v_fvarIds_2103_);
lean_inc_ref(v_names_2102_);
lean_inc_ref(v_h_u2081_2096_);
v___x_2108_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_spec__0(v_ctx_u2080_2095_, v_useAfter_2094_, v_h_u2081_2096_, v_names_2102_, v_fvarIds_2103_, v___x_2104_, v_sz_2106_, v___x_2107_, v___x_2105_, v_a_2097_, v_a_2098_, v_a_2099_, v_a_2100_);
lean_dec_ref(v___x_2104_);
if (lean_ptr_tag(v___x_2108_) == 0)
{
lean_object* v_a_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2121_; 
v_a_2109_ = lean_ctor_get(v___x_2108_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v___x_2108_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2111_ = v___x_2108_;
v_isShared_2112_ = v_isSharedCheck_2121_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_a_2109_);
lean_dec(v___x_2108_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2121_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v_fst_2113_; 
v_fst_2113_ = lean_ctor_get(v_a_2109_, 0);
lean_inc(v_fst_2113_);
lean_dec(v_a_2109_);
if (!lean_is_scalar(v_fst_2113_))
{
lean_object* v_val_2117_; lean_object* v___x_2119_; 
lean_dec_ref(v_h_u2081_2096_);
v_val_2117_ = lean_ctor_get(v_fst_2113_, 0);
lean_inc(v_val_2117_);
lean_dec_ref_known(v_fst_2113_, 1);
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 0, v_val_2117_);
v___x_2119_ = v___x_2111_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_val_2117_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
else
{
lean_object* v___x_2115_; 
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 0, v_h_u2081_2096_);
v___x_2115_ = v___x_2111_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v_h_u2081_2096_);
v___x_2115_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
return v___x_2115_;
}
}
}
}
else
{
lean_object* v_a_2122_; lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2129_; 
lean_dec_ref(v_h_u2081_2096_);
v_a_2122_ = lean_ctor_get(v___x_2108_, 0);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_2108_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2124_ = v___x_2108_;
v_isShared_2125_ = v_isSharedCheck_2129_;
goto v_resetjp_2123_;
}
else
{
lean_inc(v_a_2122_);
lean_dec(v___x_2108_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2129_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v___x_2127_; 
if (v_isShared_2125_ == 0)
{
v___x_2127_ = v___x_2124_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_a_2122_);
v___x_2127_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
return v___x_2127_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle___boxed(lean_object* v_useAfter_2130_, lean_object* v_ctx_u2080_2131_, lean_object* v_h_u2081_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_){
_start:
{
uint8_t v_useAfter_boxed_2138_; lean_object* v_res_2139_; 
v_useAfter_boxed_2138_ = lean_unbox(v_useAfter_2130_);
v_res_2139_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(v_useAfter_boxed_2138_, v_ctx_u2080_2131_, v_h_u2081_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_);
lean_dec(v_a_2136_);
lean_dec_ref(v_a_2135_);
lean_dec(v_a_2134_);
lean_dec_ref(v_a_2133_);
lean_dec_ref(v_ctx_u2080_2131_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(uint8_t v_useAfter_2140_, lean_object* v_lctx_u2080_2141_, size_t v_sz_2142_, size_t v_i_2143_, lean_object* v_bs_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
uint8_t v___x_2150_; 
v___x_2150_ = lean_usize_dec_lt(v_i_2143_, v_sz_2142_);
if (v___x_2150_ == 0)
{
lean_object* v___x_2151_; 
v___x_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2151_, 0, v_bs_2144_);
return v___x_2151_;
}
else
{
lean_object* v_v_2152_; lean_object* v___x_2153_; lean_object* v_bs_x27_2154_; lean_object* v___x_2155_; 
v_v_2152_ = lean_array_uget(v_bs_2144_, v_i_2143_);
v___x_2153_ = lean_unsigned_to_nat(0u);
v_bs_x27_2154_ = lean_array_uset(v_bs_2144_, v_i_2143_, v___x_2153_);
v___x_2155_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle(v_useAfter_2140_, v_lctx_u2080_2141_, v_v_2152_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_);
if (lean_ptr_tag(v___x_2155_) == 0)
{
lean_object* v_a_2156_; size_t v___x_2157_; size_t v___x_2158_; lean_object* v___x_2159_; 
v_a_2156_ = lean_ctor_get(v___x_2155_, 0);
lean_inc(v_a_2156_);
lean_dec_ref_known(v___x_2155_, 1);
v___x_2157_ = ((size_t)1ULL);
v___x_2158_ = lean_usize_add(v_i_2143_, v___x_2157_);
v___x_2159_ = lean_array_uset(v_bs_x27_2154_, v_i_2143_, v_a_2156_);
v_i_2143_ = v___x_2158_;
v_bs_2144_ = v___x_2159_;
goto _start;
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
lean_dec_ref(v_bs_x27_2154_);
v_a_2161_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2155_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_a_2161_);
lean_dec(v___x_2155_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2166_; 
if (v_isShared_2164_ == 0)
{
v___x_2166_ = v___x_2163_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_a_2161_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0___boxed(lean_object* v_useAfter_2169_, lean_object* v_lctx_u2080_2170_, lean_object* v_sz_2171_, lean_object* v_i_2172_, lean_object* v_bs_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
uint8_t v_useAfter_boxed_2179_; size_t v_sz_boxed_2180_; size_t v_i_boxed_2181_; lean_object* v_res_2182_; 
v_useAfter_boxed_2179_ = lean_unbox(v_useAfter_2169_);
v_sz_boxed_2180_ = lean_unbox_usize(v_sz_2171_);
lean_dec(v_sz_2171_);
v_i_boxed_2181_ = lean_unbox_usize(v_i_2172_);
lean_dec(v_i_2172_);
v_res_2182_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(v_useAfter_boxed_2179_, v_lctx_u2080_2170_, v_sz_boxed_2180_, v_i_boxed_2181_, v_bs_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec_ref(v_lctx_u2080_2170_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(uint8_t v_useAfter_2183_, lean_object* v_lctx_u2080_2184_, lean_object* v_hs_u2081_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
size_t v_sz_2191_; size_t v___x_2192_; lean_object* v___x_2193_; 
v_sz_2191_ = lean_array_size(v_hs_u2081_2185_);
v___x_2192_ = ((size_t)0ULL);
v___x_2193_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses_spec__0(v_useAfter_2183_, v_lctx_u2080_2184_, v_sz_2191_, v___x_2192_, v_hs_u2081_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses___boxed(lean_object* v_useAfter_2194_, lean_object* v_lctx_u2080_2195_, lean_object* v_hs_u2081_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_){
_start:
{
uint8_t v_useAfter_boxed_2202_; lean_object* v_res_2203_; 
v_useAfter_boxed_2202_ = lean_unbox(v_useAfter_2194_);
v_res_2203_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(v_useAfter_boxed_2202_, v_lctx_u2080_2195_, v_hs_u2081_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
lean_dec(v_a_2200_);
lean_dec_ref(v_a_2199_);
lean_dec(v_a_2198_);
lean_dec_ref(v_a_2197_);
lean_dec_ref(v_lctx_u2080_2195_);
return v_res_2203_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2(void){
_start:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; 
v___x_2208_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__1));
v___x_2209_ = l_Lean_stringToMessageData(v___x_2208_);
return v___x_2209_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4(void){
_start:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2211_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__3));
v___x_2212_ = l_Lean_stringToMessageData(v___x_2211_);
return v___x_2212_;
}
}
static lean_object* _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6(void){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__5));
v___x_2215_ = l_Lean_stringToMessageData(v___x_2214_);
return v___x_2215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(uint8_t v_useAfter_2216_, lean_object* v_g_u2080_2217_, lean_object* v_i_u2081_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v___x_2224_; lean_object* v_mctx_2225_; lean_object* v___x_2226_; 
v___x_2224_ = lean_st_ref_get(v_a_2220_);
v_mctx_2225_ = lean_ctor_get(v___x_2224_, 0);
lean_inc_ref(v_mctx_2225_);
lean_dec(v___x_2224_);
v___x_2226_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2225_, v_g_u2080_2217_);
lean_dec_ref(v_mctx_2225_);
if (lean_obj_tag(v___x_2226_) == 1)
{
lean_object* v_val_2227_; lean_object* v_lctx_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v_toInteractiveGoalCore_2233_; lean_object* v_fst_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2331_; 
v_val_2227_ = lean_ctor_get(v___x_2226_, 0);
lean_inc(v_val_2227_);
lean_dec_ref_known(v___x_2226_, 1);
v_lctx_2228_ = lean_ctor_get(v_val_2227_, 1);
lean_inc_ref(v_lctx_2228_);
lean_dec(v_val_2227_);
v___x_2229_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2221_);
v___x_2230_ = lean_box(1);
v___x_2231_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2229_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
lean_ctor_set(v___x_2231_, 2, v___x_2230_);
v___x_2232_ = l_Lean_LocalContext_sanitizeNames(v_lctx_2228_, v___x_2231_);
v_toInteractiveGoalCore_2233_ = lean_ctor_get(v_i_u2081_2218_, 0);
lean_inc_ref(v_toInteractiveGoalCore_2233_);
v_fst_2234_ = lean_ctor_get(v___x_2232_, 0);
v_isSharedCheck_2331_ = !lean_is_exclusive(v___x_2232_);
if (v_isSharedCheck_2331_ == 0)
{
lean_object* v_unused_2332_; 
v_unused_2332_ = lean_ctor_get(v___x_2232_, 1);
lean_dec(v_unused_2332_);
v___x_2236_ = v___x_2232_;
v_isShared_2237_ = v_isSharedCheck_2331_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_fst_2234_);
lean_dec(v___x_2232_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2331_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v_userName_x3f_2238_; lean_object* v_goalPrefix_2239_; lean_object* v_mvarId_2240_; lean_object* v_isRemoved_x3f_2241_; lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2328_; 
v_userName_x3f_2238_ = lean_ctor_get(v_i_u2081_2218_, 1);
v_goalPrefix_2239_ = lean_ctor_get(v_i_u2081_2218_, 2);
v_mvarId_2240_ = lean_ctor_get(v_i_u2081_2218_, 3);
v_isRemoved_x3f_2241_ = lean_ctor_get(v_i_u2081_2218_, 5);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_i_u2081_2218_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; lean_object* v_unused_2330_; 
v_unused_2329_ = lean_ctor_get(v_i_u2081_2218_, 4);
lean_dec(v_unused_2329_);
v_unused_2330_ = lean_ctor_get(v_i_u2081_2218_, 0);
lean_dec(v_unused_2330_);
v___x_2243_ = v_i_u2081_2218_;
v_isShared_2244_ = v_isSharedCheck_2328_;
goto v_resetjp_2242_;
}
else
{
lean_inc(v_isRemoved_x3f_2241_);
lean_inc(v_mvarId_2240_);
lean_inc(v_goalPrefix_2239_);
lean_inc(v_userName_x3f_2238_);
lean_dec(v_i_u2081_2218_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2328_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
lean_object* v_hyps_2245_; lean_object* v_type_2246_; lean_object* v_ctx_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2327_; 
v_hyps_2245_ = lean_ctor_get(v_toInteractiveGoalCore_2233_, 0);
v_type_2246_ = lean_ctor_get(v_toInteractiveGoalCore_2233_, 1);
v_ctx_2247_ = lean_ctor_get(v_toInteractiveGoalCore_2233_, 2);
v_isSharedCheck_2327_ = !lean_is_exclusive(v_toInteractiveGoalCore_2233_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2249_ = v_toInteractiveGoalCore_2233_;
v_isShared_2250_ = v_isSharedCheck_2327_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_ctx_2247_);
lean_inc(v_type_2246_);
lean_inc(v_hyps_2245_);
lean_dec(v_toInteractiveGoalCore_2233_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2327_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
lean_object* v___x_2251_; 
v___x_2251_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffHypotheses(v_useAfter_2216_, v_fst_2234_, v_hyps_2245_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
lean_dec(v_fst_2234_);
if (lean_ptr_tag(v___x_2251_) == 0)
{
lean_object* v_a_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v_a_2252_ = lean_ctor_get(v___x_2251_, 0);
lean_inc(v_a_2252_);
lean_dec_ref_known(v___x_2251_, 1);
v___x_2253_ = l_Lean_Expr_mvar___override(v_g_u2080_2217_);
v___x_2254_ = lean_infer_type(v___x_2253_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
if (lean_ptr_tag(v___x_2254_) == 0)
{
lean_object* v_a_2255_; lean_object* v___x_2256_; lean_object* v_a_2257_; lean_object* v___x_2259_; uint8_t v_isShared_2260_; uint8_t v_isSharedCheck_2310_; 
v_a_2255_ = lean_ctor_get(v___x_2254_, 0);
lean_inc(v_a_2255_);
lean_dec_ref_known(v___x_2254_, 1);
v___x_2256_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_a_2255_, v_a_2220_);
v_a_2257_ = lean_ctor_get(v___x_2256_, 0);
v_isSharedCheck_2310_ = !lean_is_exclusive(v___x_2256_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2259_ = v___x_2256_;
v_isShared_2260_ = v_isSharedCheck_2310_;
goto v_resetjp_2258_;
}
else
{
lean_inc(v_a_2257_);
lean_dec(v___x_2256_);
v___x_2259_ = lean_box(0);
v_isShared_2260_ = v_isSharedCheck_2310_;
goto v_resetjp_2258_;
}
v_resetjp_2258_:
{
lean_object* v___x_2261_; lean_object* v_mctx_2262_; lean_object* v___x_2263_; 
v___x_2261_ = lean_st_ref_get(v_a_2220_);
v_mctx_2262_ = lean_ctor_get(v___x_2261_, 0);
lean_inc_ref(v_mctx_2262_);
lean_dec(v___x_2261_);
v___x_2263_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2262_, v_mvarId_2240_);
lean_dec_ref(v_mctx_2262_);
if (lean_obj_tag(v___x_2263_) == 1)
{
lean_object* v_val_2264_; lean_object* v_type_2265_; lean_object* v___x_2266_; lean_object* v_a_2267_; lean_object* v___x_2268_; 
lean_del_object(v___x_2259_);
lean_del_object(v___x_2236_);
v_val_2264_ = lean_ctor_get(v___x_2263_, 0);
lean_inc(v_val_2264_);
lean_dec_ref_known(v___x_2263_, 1);
v_type_2265_ = lean_ctor_get(v_val_2264_, 2);
lean_inc_ref(v_type_2265_);
lean_dec(v_val_2264_);
v___x_2266_ = l_Lean_instantiateMVars___at___00__private_Lean_Widget_Diff_0__Lean_Widget_diffHypothesesBundle_withTypeDiff_spec__0___redArg(v_type_2265_, v_a_2220_);
v_a_2267_ = lean_ctor_get(v___x_2266_, 0);
lean_inc(v_a_2267_);
lean_dec_ref(v___x_2266_);
v___x_2268_ = l___private_Lean_Widget_Diff_0__Lean_Widget_exprDiff(v_a_2257_, v_a_2267_, v_useAfter_2216_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
if (lean_ptr_tag(v___x_2268_) == 0)
{
lean_object* v_a_2269_; lean_object* v___x_2270_; 
v_a_2269_ = lean_ctor_get(v___x_2268_, 0);
lean_inc(v_a_2269_);
lean_dec_ref_known(v___x_2268_, 1);
v___x_2270_ = l___private_Lean_Widget_Diff_0__Lean_Widget_addDiffTags(v_useAfter_2216_, v_a_2269_, v_type_2246_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
if (lean_ptr_tag(v___x_2270_) == 0)
{
lean_object* v_a_2271_; lean_object* v___x_2273_; uint8_t v_isShared_2274_; uint8_t v_isSharedCheck_2285_; 
v_a_2271_ = lean_ctor_get(v___x_2270_, 0);
v_isSharedCheck_2285_ = !lean_is_exclusive(v___x_2270_);
if (v_isSharedCheck_2285_ == 0)
{
v___x_2273_ = v___x_2270_;
v_isShared_2274_ = v_isSharedCheck_2285_;
goto v_resetjp_2272_;
}
else
{
lean_inc(v_a_2271_);
lean_dec(v___x_2270_);
v___x_2273_ = lean_box(0);
v_isShared_2274_ = v_isSharedCheck_2285_;
goto v_resetjp_2272_;
}
v_resetjp_2272_:
{
lean_object* v___x_2276_; 
if (v_isShared_2250_ == 0)
{
lean_ctor_set(v___x_2249_, 1, v_a_2271_);
lean_ctor_set(v___x_2249_, 0, v_a_2252_);
v___x_2276_ = v___x_2249_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2284_; 
v_reuseFailAlloc_2284_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2284_, 0, v_a_2252_);
lean_ctor_set(v_reuseFailAlloc_2284_, 1, v_a_2271_);
lean_ctor_set(v_reuseFailAlloc_2284_, 2, v_ctx_2247_);
v___x_2276_ = v_reuseFailAlloc_2284_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
lean_object* v___x_2277_; lean_object* v___x_2279_; 
v___x_2277_ = ((lean_object*)(l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__0));
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 4, v___x_2277_);
lean_ctor_set(v___x_2243_, 0, v___x_2276_);
v___x_2279_ = v___x_2243_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v___x_2276_);
lean_ctor_set(v_reuseFailAlloc_2283_, 1, v_userName_x3f_2238_);
lean_ctor_set(v_reuseFailAlloc_2283_, 2, v_goalPrefix_2239_);
lean_ctor_set(v_reuseFailAlloc_2283_, 3, v_mvarId_2240_);
lean_ctor_set(v_reuseFailAlloc_2283_, 4, v___x_2277_);
lean_ctor_set(v_reuseFailAlloc_2283_, 5, v_isRemoved_x3f_2241_);
v___x_2279_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
lean_object* v___x_2281_; 
if (v_isShared_2274_ == 0)
{
lean_ctor_set(v___x_2273_, 0, v___x_2279_);
v___x_2281_ = v___x_2273_;
goto v_reusejp_2280_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v___x_2279_);
v___x_2281_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2280_;
}
v_reusejp_2280_:
{
return v___x_2281_;
}
}
}
}
}
else
{
lean_object* v_a_2286_; lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2293_; 
lean_dec(v_a_2252_);
lean_del_object(v___x_2249_);
lean_dec_ref(v_ctx_2247_);
lean_del_object(v___x_2243_);
lean_dec(v_isRemoved_x3f_2241_);
lean_dec(v_mvarId_2240_);
lean_dec_ref(v_goalPrefix_2239_);
lean_dec(v_userName_x3f_2238_);
v_a_2286_ = lean_ctor_get(v___x_2270_, 0);
v_isSharedCheck_2293_ = !lean_is_exclusive(v___x_2270_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2288_ = v___x_2270_;
v_isShared_2289_ = v_isSharedCheck_2293_;
goto v_resetjp_2287_;
}
else
{
lean_inc(v_a_2286_);
lean_dec(v___x_2270_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2293_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v___x_2291_; 
if (v_isShared_2289_ == 0)
{
v___x_2291_ = v___x_2288_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_a_2286_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
else
{
lean_object* v_a_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2301_; 
lean_dec(v_a_2252_);
lean_del_object(v___x_2249_);
lean_dec_ref(v_ctx_2247_);
lean_dec_ref(v_type_2246_);
lean_del_object(v___x_2243_);
lean_dec(v_isRemoved_x3f_2241_);
lean_dec(v_mvarId_2240_);
lean_dec_ref(v_goalPrefix_2239_);
lean_dec(v_userName_x3f_2238_);
v_a_2294_ = lean_ctor_get(v___x_2268_, 0);
v_isSharedCheck_2301_ = !lean_is_exclusive(v___x_2268_);
if (v_isSharedCheck_2301_ == 0)
{
v___x_2296_ = v___x_2268_;
v_isShared_2297_ = v_isSharedCheck_2301_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_a_2294_);
lean_dec(v___x_2268_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2301_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2299_; 
if (v_isShared_2297_ == 0)
{
v___x_2299_ = v___x_2296_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_a_2294_);
v___x_2299_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
return v___x_2299_;
}
}
}
}
else
{
lean_object* v___x_2302_; lean_object* v___x_2304_; 
lean_dec(v___x_2263_);
lean_dec(v_a_2257_);
lean_dec(v_a_2252_);
lean_del_object(v___x_2249_);
lean_dec_ref(v_ctx_2247_);
lean_dec_ref(v_type_2246_);
lean_del_object(v___x_2243_);
lean_dec(v_isRemoved_x3f_2241_);
lean_dec_ref(v_goalPrefix_2239_);
lean_dec(v_userName_x3f_2238_);
v___x_2302_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__2);
if (v_isShared_2260_ == 0)
{
lean_ctor_set_tag(v___x_2259_, 2);
lean_ctor_set(v___x_2259_, 0, v_mvarId_2240_);
v___x_2304_ = v___x_2259_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_mvarId_2240_);
v___x_2304_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
lean_object* v___x_2306_; 
if (v_isShared_2237_ == 0)
{
lean_ctor_set_tag(v___x_2236_, 8);
lean_ctor_set(v___x_2236_, 1, v___x_2304_);
lean_ctor_set(v___x_2236_, 0, v___x_2302_);
v___x_2306_ = v___x_2236_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v___x_2302_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v___x_2304_);
v___x_2306_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
lean_object* v___x_2307_; 
v___x_2307_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_2306_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
return v___x_2307_;
}
}
}
}
}
else
{
lean_object* v_a_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2318_; 
lean_dec(v_a_2252_);
lean_del_object(v___x_2249_);
lean_dec_ref(v_ctx_2247_);
lean_dec_ref(v_type_2246_);
lean_del_object(v___x_2243_);
lean_dec(v_isRemoved_x3f_2241_);
lean_dec(v_mvarId_2240_);
lean_dec_ref(v_goalPrefix_2239_);
lean_dec(v_userName_x3f_2238_);
lean_del_object(v___x_2236_);
v_a_2311_ = lean_ctor_get(v___x_2254_, 0);
v_isSharedCheck_2318_ = !lean_is_exclusive(v___x_2254_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2313_ = v___x_2254_;
v_isShared_2314_ = v_isSharedCheck_2318_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_a_2311_);
lean_dec(v___x_2254_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2318_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2316_; 
if (v_isShared_2314_ == 0)
{
v___x_2316_ = v___x_2313_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v_a_2311_);
v___x_2316_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
return v___x_2316_;
}
}
}
}
else
{
lean_object* v_a_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2326_; 
lean_del_object(v___x_2249_);
lean_dec_ref(v_ctx_2247_);
lean_dec_ref(v_type_2246_);
lean_del_object(v___x_2243_);
lean_dec(v_isRemoved_x3f_2241_);
lean_dec(v_mvarId_2240_);
lean_dec_ref(v_goalPrefix_2239_);
lean_dec(v_userName_x3f_2238_);
lean_del_object(v___x_2236_);
lean_dec(v_g_u2080_2217_);
v_a_2319_ = lean_ctor_get(v___x_2251_, 0);
v_isSharedCheck_2326_ = !lean_is_exclusive(v___x_2251_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2321_ = v___x_2251_;
v_isShared_2322_ = v_isSharedCheck_2326_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_a_2319_);
lean_dec(v___x_2251_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2326_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v___x_2324_; 
if (v_isShared_2322_ == 0)
{
v___x_2324_ = v___x_2321_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v_a_2319_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
lean_dec(v___x_2226_);
lean_dec_ref(v_i_u2081_2218_);
v___x_2333_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__4);
v___x_2334_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2334_, 0, v_g_u2080_2217_);
v___x_2335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2333_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
v___x_2336_ = lean_obj_once(&l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6, &l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6_once, _init_l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___closed__6);
v___x_2337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2335_);
lean_ctor_set(v___x_2337_, 1, v___x_2336_);
v___x_2338_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_2337_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_);
return v___x_2338_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal___boxed(lean_object* v_useAfter_2339_, lean_object* v_g_u2080_2340_, lean_object* v_i_u2081_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_){
_start:
{
uint8_t v_useAfter_boxed_2347_; lean_object* v_res_2348_; 
v_useAfter_boxed_2347_ = lean_unbox(v_useAfter_2339_);
v_res_2348_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(v_useAfter_boxed_2347_, v_g_u2080_2340_, v_i_u2081_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_);
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
lean_dec(v_a_2343_);
lean_dec_ref(v_a_2342_);
return v_res_2348_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(lean_object* v_opts_2349_, lean_object* v_opt_2350_){
_start:
{
lean_object* v_name_2351_; lean_object* v_defValue_2352_; lean_object* v_map_2353_; lean_object* v___x_2354_; 
v_name_2351_ = lean_ctor_get(v_opt_2350_, 0);
v_defValue_2352_ = lean_ctor_get(v_opt_2350_, 1);
v_map_2353_ = lean_ctor_get(v_opts_2349_, 0);
v___x_2354_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2353_, v_name_2351_);
if (!lean_is_scalar(v___x_2354_))
{
lean_object* v_val_2356_; 
v_val_2356_ = lean_ctor_get(v___x_2354_, 0);
lean_inc(v_val_2356_);
lean_dec_ref_known(v___x_2354_, 1);
if (lean_obj_tag(v_val_2356_) == 1)
{
uint8_t v_v_2357_; 
v_v_2357_ = lean_ctor_get_uint8(v_val_2356_, 0);
lean_dec_ref_known(v_val_2356_, 0);
return v_v_2357_;
}
else
{
uint8_t v___x_2358_; 
lean_dec(v_val_2356_);
v___x_2358_ = lean_unbox(v_defValue_2352_);
return v___x_2358_;
}
}
else
{
uint8_t v___x_2355_; 
v___x_2355_ = lean_unbox(v_defValue_2352_);
return v___x_2355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0___boxed(lean_object* v_opts_2359_, lean_object* v_opt_2360_){
_start:
{
uint8_t v_res_2361_; lean_object* v_r_2362_; 
v_res_2361_ = l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(v_opts_2359_, v_opt_2360_);
lean_dec_ref(v_opt_2360_);
lean_dec_ref(v_opts_2359_);
v_r_2362_ = lean_box(v_res_2361_);
return v_r_2362_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(lean_object* v_x_2363_, lean_object* v_x_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_){
_start:
{
if (!lean_is_scalar(v_x_2364_))
{
lean_object* v_head_2371_; lean_object* v_tail_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v_head_2371_ = lean_ctor_get(v_x_2364_, 0);
lean_inc_n(v_head_2371_, 2);
v_tail_2372_ = lean_ctor_get(v_x_2364_, 1);
lean_inc(v_tail_2372_);
lean_dec_ref_known(v_x_2364_, 2);
v___x_2373_ = l_Lean_Expr_mvar___override(v_head_2371_);
v___x_2374_ = l_Lean_Meta_getMVars(v___x_2373_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_);
if (lean_ptr_tag(v___x_2374_) == 0)
{
lean_object* v_a_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
lean_inc(v_a_2375_);
lean_dec_ref_known(v___x_2374_, 1);
v___x_2376_ = l_Lean_MVarIdSet_ofArray(v_a_2375_);
lean_dec(v_a_2375_);
v___x_2377_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MVarIdSet_insert_spec__1___redArg(v_head_2371_, v___x_2376_, v_x_2363_);
v_x_2363_ = v___x_2377_;
v_x_2364_ = v_tail_2372_;
goto _start;
}
else
{
lean_object* v_a_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2386_; 
lean_dec(v_tail_2372_);
lean_dec(v_head_2371_);
lean_dec(v_x_2363_);
v_a_2379_ = lean_ctor_get(v___x_2374_, 0);
v_isSharedCheck_2386_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2381_ = v___x_2374_;
v_isShared_2382_ = v_isSharedCheck_2386_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_a_2379_);
lean_dec(v___x_2374_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2386_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v___x_2384_; 
if (v_isShared_2382_ == 0)
{
v___x_2384_ = v___x_2381_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v_a_2379_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
}
}
else
{
lean_object* v___x_2370_; 
v___x_2370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2370_, 0, v_x_2363_);
return v___x_2370_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1___boxed(lean_object* v_x_2387_, lean_object* v_x_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(v_x_2387_, v_x_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v___y_2390_);
lean_dec_ref(v___y_2389_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(lean_object* v_lctx_2395_, lean_object* v_localInsts_2396_, lean_object* v_x_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_){
_start:
{
lean_object* v___x_2403_; 
v___x_2403_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2395_, v_localInsts_2396_, v_x_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_);
if (lean_ptr_tag(v___x_2403_) == 0)
{
lean_object* v_a_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2411_; 
v_a_2404_ = lean_ctor_get(v___x_2403_, 0);
v_isSharedCheck_2411_ = !lean_is_exclusive(v___x_2403_);
if (v_isSharedCheck_2411_ == 0)
{
v___x_2406_ = v___x_2403_;
v_isShared_2407_ = v_isSharedCheck_2411_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_a_2404_);
lean_dec(v___x_2403_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2411_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v___x_2409_; 
if (v_isShared_2407_ == 0)
{
v___x_2409_ = v___x_2406_;
goto v_reusejp_2408_;
}
else
{
lean_object* v_reuseFailAlloc_2410_; 
v_reuseFailAlloc_2410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2410_, 0, v_a_2404_);
v___x_2409_ = v_reuseFailAlloc_2410_;
goto v_reusejp_2408_;
}
v_reusejp_2408_:
{
return v___x_2409_;
}
}
}
else
{
lean_object* v_a_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2419_; 
v_a_2412_ = lean_ctor_get(v___x_2403_, 0);
v_isSharedCheck_2419_ = !lean_is_exclusive(v___x_2403_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2414_ = v___x_2403_;
v_isShared_2415_ = v_isSharedCheck_2419_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_a_2412_);
lean_dec(v___x_2403_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2419_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v___x_2417_; 
if (v_isShared_2415_ == 0)
{
v___x_2417_ = v___x_2414_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v_a_2412_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg___boxed(lean_object* v_lctx_2420_, lean_object* v_localInsts_2421_, lean_object* v_x_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_){
_start:
{
lean_object* v_res_2428_; 
v_res_2428_ = l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(v_lctx_2420_, v_localInsts_2421_, v_x_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
return v_res_2428_;
}
}
static lean_object* _init_l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___x_2430_ = ((lean_object*)(l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__0));
v___x_2431_ = l_Lean_stringToMessageData(v___x_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(lean_object* v_goal_2432_, lean_object* v_action_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_){
_start:
{
lean_object* v___x_2439_; lean_object* v_mctx_2440_; lean_object* v___x_2441_; 
v___x_2439_ = lean_st_ref_get(v___y_2435_);
v_mctx_2440_ = lean_ctor_get(v___x_2439_, 0);
lean_inc_ref(v_mctx_2440_);
lean_dec(v___x_2439_);
v___x_2441_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2440_, v_goal_2432_);
lean_dec_ref(v_mctx_2440_);
if (lean_obj_tag(v___x_2441_) == 1)
{
lean_object* v_val_2442_; lean_object* v_lctx_2443_; lean_object* v_localInstances_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v_fst_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; 
lean_dec(v_goal_2432_);
v_val_2442_ = lean_ctor_get(v___x_2441_, 0);
lean_inc(v_val_2442_);
lean_dec_ref_known(v___x_2441_, 1);
v_lctx_2443_ = lean_ctor_get(v_val_2442_, 1);
v_localInstances_2444_ = lean_ctor_get(v_val_2442_, 4);
lean_inc_ref(v_localInstances_2444_);
v___x_2445_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2436_);
v___x_2446_ = lean_box(1);
v___x_2447_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2447_, 0, v___x_2445_);
lean_ctor_set(v___x_2447_, 1, v___x_2446_);
lean_ctor_set(v___x_2447_, 2, v___x_2446_);
lean_inc_ref(v_lctx_2443_);
v___x_2448_ = l_Lean_LocalContext_sanitizeNames(v_lctx_2443_, v___x_2447_);
v_fst_2449_ = lean_ctor_get(v___x_2448_, 0);
lean_inc_n(v_fst_2449_, 2);
lean_dec_ref(v___x_2448_);
v___x_2450_ = lean_apply_2(v_action_2433_, v_fst_2449_, v_val_2442_);
v___x_2451_ = l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(v_fst_2449_, v_localInstances_2444_, v___x_2450_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
return v___x_2451_;
}
else
{
lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; 
lean_dec(v___x_2441_);
lean_dec_ref(v_action_2433_);
v___x_2452_ = lean_obj_once(&l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1, &l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1_once, _init_l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___closed__1);
v___x_2453_ = l_Lean_MessageData_ofName(v_goal_2432_);
v___x_2454_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2454_, 0, v___x_2452_);
lean_ctor_set(v___x_2454_, 1, v___x_2453_);
v___x_2455_ = l_Lean_throwError___at___00__private_Lean_Widget_Diff_0__Lean_Widget_exprDiffCore_piDiff_spec__3___redArg(v___x_2454_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
return v___x_2455_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg___boxed(lean_object* v_goal_2456_, lean_object* v_action_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_){
_start:
{
lean_object* v_res_2463_; 
v_res_2463_ = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_goal_2456_, v_action_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
lean_dec(v___y_2461_);
lean_dec_ref(v___y_2460_);
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
return v_res_2463_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(lean_object* v___x_2464_, lean_object* v_x_2465_){
_start:
{
if (!lean_is_scalar(v_x_2465_))
{
lean_object* v_head_2467_; lean_object* v_tail_2468_; uint8_t v___x_2469_; 
v_head_2467_ = lean_ctor_get(v_x_2465_, 0);
v_tail_2468_ = lean_ctor_get(v_x_2465_, 1);
v___x_2469_ = l_Lean_instBEqMVarId_beq(v_head_2467_, v___x_2464_);
if (v___x_2469_ == 0)
{
v_x_2465_ = v_tail_2468_;
goto _start;
}
else
{
return v___x_2469_;
}
}
else
{
uint8_t v___x_2466_; 
v___x_2466_ = 0;
return v___x_2466_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4___boxed(lean_object* v___x_2471_, lean_object* v_x_2472_){
_start:
{
uint8_t v_res_2473_; lean_object* v_r_2474_; 
v_res_2473_ = l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(v___x_2471_, v_x_2472_);
lean_dec(v_x_2472_);
lean_dec(v___x_2471_);
v_r_2474_ = lean_box(v_res_2473_);
return v_r_2474_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(lean_object* v_t_2475_, lean_object* v_k_2476_){
_start:
{
if (!lean_is_scalar(v_t_2475_))
{
lean_object* v_k_2477_; lean_object* v_v_2478_; lean_object* v_l_2479_; lean_object* v_r_2480_; uint8_t v___x_2481_; 
v_k_2477_ = lean_ctor_get(v_t_2475_, 1);
v_v_2478_ = lean_ctor_get(v_t_2475_, 2);
v_l_2479_ = lean_ctor_get(v_t_2475_, 3);
v_r_2480_ = lean_ctor_get(v_t_2475_, 4);
v___x_2481_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2476_, v_k_2477_);
switch(v___x_2481_)
{
case 0:
{
v_t_2475_ = v_l_2479_;
goto _start;
}
case 1:
{
lean_object* v___x_2483_; 
lean_inc(v_v_2478_);
v___x_2483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2483_, 0, v_v_2478_);
return v___x_2483_;
}
case 2:
{
v_t_2475_ = v_r_2480_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2485_; 
v___x_2485_ = lean_box(0);
return v___x_2485_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg___boxed(lean_object* v_t_2486_, lean_object* v_k_2487_){
_start:
{
lean_object* v_res_2488_; 
v_res_2488_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(v_t_2486_, v_k_2487_);
lean_dec(v_k_2487_);
lean_dec(v_t_2486_);
return v_res_2488_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(lean_object* v_k_2489_, lean_object* v_t_2490_){
_start:
{
if (!lean_is_scalar(v_t_2490_))
{
lean_object* v_k_2491_; lean_object* v_l_2492_; lean_object* v_r_2493_; uint8_t v___x_2494_; 
v_k_2491_ = lean_ctor_get(v_t_2490_, 1);
v_l_2492_ = lean_ctor_get(v_t_2490_, 3);
v_r_2493_ = lean_ctor_get(v_t_2490_, 4);
v___x_2494_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2489_, v_k_2491_);
switch(v___x_2494_)
{
case 0:
{
v_t_2490_ = v_l_2492_;
goto _start;
}
case 1:
{
uint8_t v___x_2496_; 
v___x_2496_ = 1;
return v___x_2496_;
}
case 2:
{
v_t_2490_ = v_r_2493_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_2498_; 
v___x_2498_ = 0;
return v___x_2498_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg___boxed(lean_object* v_k_2499_, lean_object* v_t_2500_){
_start:
{
uint8_t v_res_2501_; lean_object* v_r_2502_; 
v_res_2501_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(v_k_2499_, v_t_2500_);
lean_dec(v_t_2500_);
lean_dec(v_k_2499_);
v_r_2502_ = lean_box(v_res_2501_);
return v_r_2502_;
}
}
LEAN_EXPORT uint8_t l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(lean_object* v_a_2503_, uint8_t v___x_2504_, lean_object* v_before_2505_, lean_object* v_after_2506_){
_start:
{
lean_object* v___x_2507_; 
v___x_2507_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(v_a_2503_, v_before_2505_);
if (!lean_is_scalar(v___x_2507_))
{
lean_object* v_val_2508_; uint8_t v___x_2509_; 
v_val_2508_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_val_2508_);
lean_dec_ref_known(v___x_2507_, 1);
v___x_2509_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(v_after_2506_, v_val_2508_);
lean_dec(v_val_2508_);
return v___x_2509_;
}
else
{
return v___x_2504_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0___boxed(lean_object* v_a_2510_, lean_object* v___x_2511_, lean_object* v_before_2512_, lean_object* v_after_2513_){
_start:
{
uint8_t v___x_2605__boxed_2514_; uint8_t v_res_2515_; lean_object* v_r_2516_; 
v___x_2605__boxed_2514_ = lean_unbox(v___x_2511_);
v_res_2515_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(v_a_2510_, v___x_2605__boxed_2514_, v_before_2512_, v_after_2513_);
lean_dec(v_after_2513_);
lean_dec(v_before_2512_);
lean_dec(v_a_2510_);
v_r_2516_ = lean_box(v_res_2515_);
return v_r_2516_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(uint8_t v_useAfter_2517_, lean_object* v_a_2518_, lean_object* v___x_2519_, lean_object* v_x_2520_){
_start:
{
if (!lean_is_scalar(v_x_2520_))
{
lean_object* v_head_2522_; lean_object* v_tail_2523_; uint8_t v___y_2525_; uint8_t v___x_2528_; 
v_head_2522_ = lean_ctor_get(v_x_2520_, 0);
v_tail_2523_ = lean_ctor_get(v_x_2520_, 1);
v___x_2528_ = 0;
if (v_useAfter_2517_ == 0)
{
uint8_t v___x_2529_; 
v___x_2529_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(v_a_2518_, v___x_2528_, v___x_2519_, v_head_2522_);
v___y_2525_ = v___x_2529_;
goto v___jp_2524_;
}
else
{
uint8_t v___x_2530_; 
v___x_2530_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___lam__0(v_a_2518_, v___x_2528_, v_head_2522_, v___x_2519_);
v___y_2525_ = v___x_2530_;
goto v___jp_2524_;
}
v___jp_2524_:
{
if (v___y_2525_ == 0)
{
v_x_2520_ = v_tail_2523_;
goto _start;
}
else
{
lean_object* v___x_2527_; 
lean_inc(v_head_2522_);
v___x_2527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2527_, 0, v_head_2522_);
return v___x_2527_;
}
}
}
else
{
lean_object* v___x_2521_; 
v___x_2521_ = lean_box(0);
return v___x_2521_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5___boxed(lean_object* v_useAfter_2531_, lean_object* v_a_2532_, lean_object* v___x_2533_, lean_object* v_x_2534_){
_start:
{
uint8_t v_useAfter_boxed_2535_; lean_object* v_res_2536_; 
v_useAfter_boxed_2535_ = lean_unbox(v_useAfter_2531_);
v_res_2536_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(v_useAfter_boxed_2535_, v_a_2532_, v___x_2533_, v_x_2534_);
lean_dec(v_x_2534_);
lean_dec(v___x_2533_);
lean_dec(v_a_2532_);
return v_res_2536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0(lean_object* v_mvarId_2537_, lean_object* v___y_2538_, uint8_t v_useAfter_2539_, lean_object* v_a_2540_, lean_object* v_v_2541_, uint8_t v___x_2542_, lean_object* v_toInteractiveGoalCore_2543_, lean_object* v_userName_x3f_2544_, lean_object* v_goalPrefix_2545_, lean_object* v_isInserted_x3f_2546_, lean_object* v_isRemoved_x3f_2547_, lean_object* v___lctx_u2081_2548_, lean_object* v___md_u2081_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_){
_start:
{
uint8_t v___x_2555_; 
v___x_2555_ = l_List_any___at___00Lean_Widget_diffInteractiveGoals_spec__4(v_mvarId_2537_, v___y_2538_);
if (v___x_2555_ == 0)
{
lean_object* v___x_2556_; 
v___x_2556_ = l_List_find_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__5(v_useAfter_2539_, v_a_2540_, v_mvarId_2537_, v___y_2538_);
if (lean_obj_tag(v___x_2556_) == 1)
{
lean_object* v_val_2557_; lean_object* v___x_2558_; 
lean_dec(v_isRemoved_x3f_2547_);
lean_dec(v_isInserted_x3f_2546_);
lean_dec_ref(v_goalPrefix_2545_);
lean_dec(v_userName_x3f_2544_);
lean_dec_ref(v_toInteractiveGoalCore_2543_);
lean_dec(v_mvarId_2537_);
v_val_2557_ = lean_ctor_get(v___x_2556_, 0);
lean_inc(v_val_2557_);
lean_dec_ref_known(v___x_2556_, 1);
v___x_2558_ = l___private_Lean_Widget_Diff_0__Lean_Widget_diffInteractiveGoal(v_useAfter_2539_, v_val_2557_, v_v_2541_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_);
return v___x_2558_;
}
else
{
lean_dec(v___x_2556_);
lean_dec(v_v_2541_);
if (v_useAfter_2539_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
lean_dec(v_isRemoved_x3f_2547_);
v___x_2559_ = lean_box(v___x_2542_);
v___x_2560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
v___x_2561_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2561_, 0, v_toInteractiveGoalCore_2543_);
lean_ctor_set(v___x_2561_, 1, v_userName_x3f_2544_);
lean_ctor_set(v___x_2561_, 2, v_goalPrefix_2545_);
lean_ctor_set(v___x_2561_, 3, v_mvarId_2537_);
lean_ctor_set(v___x_2561_, 4, v_isInserted_x3f_2546_);
lean_ctor_set(v___x_2561_, 5, v___x_2560_);
v___x_2562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2562_, 0, v___x_2561_);
return v___x_2562_;
}
else
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
lean_dec(v_isInserted_x3f_2546_);
v___x_2563_ = lean_box(v___x_2542_);
v___x_2564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2563_);
v___x_2565_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2565_, 0, v_toInteractiveGoalCore_2543_);
lean_ctor_set(v___x_2565_, 1, v_userName_x3f_2544_);
lean_ctor_set(v___x_2565_, 2, v_goalPrefix_2545_);
lean_ctor_set(v___x_2565_, 3, v_mvarId_2537_);
lean_ctor_set(v___x_2565_, 4, v___x_2564_);
lean_ctor_set(v___x_2565_, 5, v_isRemoved_x3f_2547_);
v___x_2566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2566_, 0, v___x_2565_);
return v___x_2566_;
}
}
}
else
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
lean_dec(v_isInserted_x3f_2546_);
lean_dec(v_v_2541_);
v___x_2567_ = lean_box(0);
v___x_2568_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2568_, 0, v_toInteractiveGoalCore_2543_);
lean_ctor_set(v___x_2568_, 1, v_userName_x3f_2544_);
lean_ctor_set(v___x_2568_, 2, v_goalPrefix_2545_);
lean_ctor_set(v___x_2568_, 3, v_mvarId_2537_);
lean_ctor_set(v___x_2568_, 4, v___x_2567_);
lean_ctor_set(v___x_2568_, 5, v_isRemoved_x3f_2547_);
v___x_2569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2569_, 0, v___x_2568_);
return v___x_2569_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed(lean_object** _args){
lean_object* v_mvarId_2570_ = _args[0];
lean_object* v___y_2571_ = _args[1];
lean_object* v_useAfter_2572_ = _args[2];
lean_object* v_a_2573_ = _args[3];
lean_object* v_v_2574_ = _args[4];
lean_object* v___x_2575_ = _args[5];
lean_object* v_toInteractiveGoalCore_2576_ = _args[6];
lean_object* v_userName_x3f_2577_ = _args[7];
lean_object* v_goalPrefix_2578_ = _args[8];
lean_object* v_isInserted_x3f_2579_ = _args[9];
lean_object* v_isRemoved_x3f_2580_ = _args[10];
lean_object* v___lctx_u2081_2581_ = _args[11];
lean_object* v___md_u2081_2582_ = _args[12];
lean_object* v___y_2583_ = _args[13];
lean_object* v___y_2584_ = _args[14];
lean_object* v___y_2585_ = _args[15];
lean_object* v___y_2586_ = _args[16];
lean_object* v___y_2587_ = _args[17];
_start:
{
uint8_t v_useAfter_boxed_2588_; uint8_t v___x_2647__boxed_2589_; lean_object* v_res_2590_; 
v_useAfter_boxed_2588_ = lean_unbox(v_useAfter_2572_);
v___x_2647__boxed_2589_ = lean_unbox(v___x_2575_);
v_res_2590_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0(v_mvarId_2570_, v___y_2571_, v_useAfter_boxed_2588_, v_a_2573_, v_v_2574_, v___x_2647__boxed_2589_, v_toInteractiveGoalCore_2576_, v_userName_x3f_2577_, v_goalPrefix_2578_, v_isInserted_x3f_2579_, v_isRemoved_x3f_2580_, v___lctx_u2081_2581_, v___md_u2081_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_);
lean_dec(v___y_2586_);
lean_dec_ref(v___y_2585_);
lean_dec(v___y_2584_);
lean_dec_ref(v___y_2583_);
lean_dec_ref(v___md_u2081_2582_);
lean_dec_ref(v___lctx_u2081_2581_);
lean_dec(v_a_2573_);
lean_dec(v___y_2571_);
return v_res_2590_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(lean_object* v___y_2591_, uint8_t v_useAfter_2592_, lean_object* v_a_2593_, uint8_t v___x_2594_, size_t v_sz_2595_, size_t v_i_2596_, lean_object* v_bs_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
uint8_t v___x_2603_; 
v___x_2603_ = lean_usize_dec_lt(v_i_2596_, v_sz_2595_);
if (v___x_2603_ == 0)
{
lean_object* v___x_2604_; 
lean_dec(v_a_2593_);
lean_dec(v___y_2591_);
v___x_2604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2604_, 0, v_bs_2597_);
return v___x_2604_;
}
else
{
lean_object* v_v_2605_; lean_object* v_toInteractiveGoalCore_2606_; lean_object* v_userName_x3f_2607_; lean_object* v_goalPrefix_2608_; lean_object* v_mvarId_2609_; lean_object* v_isInserted_x3f_2610_; lean_object* v_isRemoved_x3f_2611_; lean_object* v___x_2612_; lean_object* v_bs_x27_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___f_2616_; lean_object* v___x_2617_; 
v_v_2605_ = lean_array_uget(v_bs_2597_, v_i_2596_);
v_toInteractiveGoalCore_2606_ = lean_ctor_get(v_v_2605_, 0);
lean_inc_ref(v_toInteractiveGoalCore_2606_);
v_userName_x3f_2607_ = lean_ctor_get(v_v_2605_, 1);
lean_inc(v_userName_x3f_2607_);
v_goalPrefix_2608_ = lean_ctor_get(v_v_2605_, 2);
lean_inc_ref(v_goalPrefix_2608_);
v_mvarId_2609_ = lean_ctor_get(v_v_2605_, 3);
lean_inc_n(v_mvarId_2609_, 2);
v_isInserted_x3f_2610_ = lean_ctor_get(v_v_2605_, 4);
lean_inc(v_isInserted_x3f_2610_);
v_isRemoved_x3f_2611_ = lean_ctor_get(v_v_2605_, 5);
lean_inc(v_isRemoved_x3f_2611_);
v___x_2612_ = lean_unsigned_to_nat(0u);
v_bs_x27_2613_ = lean_array_uset(v_bs_2597_, v_i_2596_, v___x_2612_);
v___x_2614_ = lean_box(v_useAfter_2592_);
v___x_2615_ = lean_box(v___x_2594_);
lean_inc(v_a_2593_);
lean_inc(v___y_2591_);
v___f_2616_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed), 18, 11);
lean_closure_set(v___f_2616_, 0, v_mvarId_2609_);
lean_closure_set(v___f_2616_, 1, v___y_2591_);
lean_closure_set(v___f_2616_, 2, v___x_2614_);
lean_closure_set(v___f_2616_, 3, v_a_2593_);
lean_closure_set(v___f_2616_, 4, v_v_2605_);
lean_closure_set(v___f_2616_, 5, v___x_2615_);
lean_closure_set(v___f_2616_, 6, v_toInteractiveGoalCore_2606_);
lean_closure_set(v___f_2616_, 7, v_userName_x3f_2607_);
lean_closure_set(v___f_2616_, 8, v_goalPrefix_2608_);
lean_closure_set(v___f_2616_, 9, v_isInserted_x3f_2610_);
lean_closure_set(v___f_2616_, 10, v_isRemoved_x3f_2611_);
v___x_2617_ = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_mvarId_2609_, v___f_2616_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
if (lean_ptr_tag(v___x_2617_) == 0)
{
lean_object* v_a_2618_; size_t v___x_2619_; size_t v___x_2620_; lean_object* v___x_2621_; 
v_a_2618_ = lean_ctor_get(v___x_2617_, 0);
lean_inc(v_a_2618_);
lean_dec_ref_known(v___x_2617_, 1);
v___x_2619_ = ((size_t)1ULL);
v___x_2620_ = lean_usize_add(v_i_2596_, v___x_2619_);
v___x_2621_ = lean_array_uset(v_bs_x27_2613_, v_i_2596_, v_a_2618_);
v_i_2596_ = v___x_2620_;
v_bs_2597_ = v___x_2621_;
goto _start;
}
else
{
lean_object* v_a_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2630_; 
lean_dec_ref(v_bs_x27_2613_);
lean_dec(v_a_2593_);
lean_dec(v___y_2591_);
v_a_2623_ = lean_ctor_get(v___x_2617_, 0);
v_isSharedCheck_2630_ = !lean_is_exclusive(v___x_2617_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2625_ = v___x_2617_;
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_a_2623_);
lean_dec(v___x_2617_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v___x_2628_; 
if (v_isShared_2626_ == 0)
{
v___x_2628_ = v___x_2625_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v_a_2623_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
return v___x_2628_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8___boxed(lean_object* v___y_2631_, lean_object* v_useAfter_2632_, lean_object* v_a_2633_, lean_object* v___x_2634_, lean_object* v_sz_2635_, lean_object* v_i_2636_, lean_object* v_bs_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
uint8_t v_useAfter_boxed_2643_; uint8_t v___x_2701__boxed_2644_; size_t v_sz_boxed_2645_; size_t v_i_boxed_2646_; lean_object* v_res_2647_; 
v_useAfter_boxed_2643_ = lean_unbox(v_useAfter_2632_);
v___x_2701__boxed_2644_ = lean_unbox(v___x_2634_);
v_sz_boxed_2645_ = lean_unbox_usize(v_sz_2635_);
lean_dec(v_sz_2635_);
v_i_boxed_2646_ = lean_unbox_usize(v_i_2636_);
lean_dec(v_i_2636_);
v_res_2647_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(v___y_2631_, v_useAfter_boxed_2643_, v_a_2633_, v___x_2701__boxed_2644_, v_sz_boxed_2645_, v_i_boxed_2646_, v_bs_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_);
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(uint8_t v_useAfter_2648_, lean_object* v_a_2649_, lean_object* v___y_2650_, uint8_t v___x_2651_, size_t v_sz_2652_, size_t v_i_2653_, lean_object* v_bs_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_){
_start:
{
uint8_t v___x_2660_; 
v___x_2660_ = lean_usize_dec_lt(v_i_2653_, v_sz_2652_);
if (v___x_2660_ == 0)
{
lean_object* v___x_2661_; 
lean_dec(v___y_2650_);
lean_dec(v_a_2649_);
v___x_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2661_, 0, v_bs_2654_);
return v___x_2661_;
}
else
{
lean_object* v_v_2662_; lean_object* v_toInteractiveGoalCore_2663_; lean_object* v_userName_x3f_2664_; lean_object* v_goalPrefix_2665_; lean_object* v_mvarId_2666_; lean_object* v_isInserted_x3f_2667_; lean_object* v_isRemoved_x3f_2668_; lean_object* v___x_2669_; lean_object* v_bs_x27_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___f_2673_; lean_object* v___x_2674_; 
v_v_2662_ = lean_array_uget(v_bs_2654_, v_i_2653_);
v_toInteractiveGoalCore_2663_ = lean_ctor_get(v_v_2662_, 0);
lean_inc_ref(v_toInteractiveGoalCore_2663_);
v_userName_x3f_2664_ = lean_ctor_get(v_v_2662_, 1);
lean_inc(v_userName_x3f_2664_);
v_goalPrefix_2665_ = lean_ctor_get(v_v_2662_, 2);
lean_inc_ref(v_goalPrefix_2665_);
v_mvarId_2666_ = lean_ctor_get(v_v_2662_, 3);
lean_inc_n(v_mvarId_2666_, 2);
v_isInserted_x3f_2667_ = lean_ctor_get(v_v_2662_, 4);
lean_inc(v_isInserted_x3f_2667_);
v_isRemoved_x3f_2668_ = lean_ctor_get(v_v_2662_, 5);
lean_inc(v_isRemoved_x3f_2668_);
v___x_2669_ = lean_unsigned_to_nat(0u);
v_bs_x27_2670_ = lean_array_uset(v_bs_2654_, v_i_2653_, v___x_2669_);
v___x_2671_ = lean_box(v_useAfter_2648_);
v___x_2672_ = lean_box(v___x_2651_);
lean_inc(v_a_2649_);
lean_inc(v___y_2650_);
v___f_2673_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___lam__0___boxed), 18, 11);
lean_closure_set(v___f_2673_, 0, v_mvarId_2666_);
lean_closure_set(v___f_2673_, 1, v___y_2650_);
lean_closure_set(v___f_2673_, 2, v___x_2671_);
lean_closure_set(v___f_2673_, 3, v_a_2649_);
lean_closure_set(v___f_2673_, 4, v_v_2662_);
lean_closure_set(v___f_2673_, 5, v___x_2672_);
lean_closure_set(v___f_2673_, 6, v_toInteractiveGoalCore_2663_);
lean_closure_set(v___f_2673_, 7, v_userName_x3f_2664_);
lean_closure_set(v___f_2673_, 8, v_goalPrefix_2665_);
lean_closure_set(v___f_2673_, 9, v_isInserted_x3f_2667_);
lean_closure_set(v___f_2673_, 10, v_isRemoved_x3f_2668_);
v___x_2674_ = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_mvarId_2666_, v___f_2673_, v___y_2655_, v___y_2656_, v___y_2657_, v___y_2658_);
if (lean_ptr_tag(v___x_2674_) == 0)
{
lean_object* v_a_2675_; size_t v___x_2676_; size_t v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; 
v_a_2675_ = lean_ctor_get(v___x_2674_, 0);
lean_inc(v_a_2675_);
lean_dec_ref_known(v___x_2674_, 1);
v___x_2676_ = ((size_t)1ULL);
v___x_2677_ = lean_usize_add(v_i_2653_, v___x_2676_);
v___x_2678_ = lean_array_uset(v_bs_x27_2670_, v_i_2653_, v_a_2675_);
v___x_2679_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7_spec__8(v___y_2650_, v_useAfter_2648_, v_a_2649_, v___x_2651_, v_sz_2652_, v___x_2677_, v___x_2678_, v___y_2655_, v___y_2656_, v___y_2657_, v___y_2658_);
return v___x_2679_;
}
else
{
lean_object* v_a_2680_; lean_object* v___x_2682_; uint8_t v_isShared_2683_; uint8_t v_isSharedCheck_2687_; 
lean_dec_ref(v_bs_x27_2670_);
lean_dec(v___y_2650_);
lean_dec(v_a_2649_);
v_a_2680_ = lean_ctor_get(v___x_2674_, 0);
v_isSharedCheck_2687_ = !lean_is_exclusive(v___x_2674_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2682_ = v___x_2674_;
v_isShared_2683_ = v_isSharedCheck_2687_;
goto v_resetjp_2681_;
}
else
{
lean_inc(v_a_2680_);
lean_dec(v___x_2674_);
v___x_2682_ = lean_box(0);
v_isShared_2683_ = v_isSharedCheck_2687_;
goto v_resetjp_2681_;
}
v_resetjp_2681_:
{
lean_object* v___x_2685_; 
if (v_isShared_2683_ == 0)
{
v___x_2685_ = v___x_2682_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v_a_2680_);
v___x_2685_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
return v___x_2685_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7___boxed(lean_object* v_useAfter_2688_, lean_object* v_a_2689_, lean_object* v___y_2690_, lean_object* v___x_2691_, lean_object* v_sz_2692_, lean_object* v_i_2693_, lean_object* v_bs_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
uint8_t v_useAfter_boxed_2700_; uint8_t v___x_2765__boxed_2701_; size_t v_sz_boxed_2702_; size_t v_i_boxed_2703_; lean_object* v_res_2704_; 
v_useAfter_boxed_2700_ = lean_unbox(v_useAfter_2688_);
v___x_2765__boxed_2701_ = lean_unbox(v___x_2691_);
v_sz_boxed_2702_ = lean_unbox_usize(v_sz_2692_);
lean_dec(v_sz_2692_);
v_i_boxed_2703_ = lean_unbox_usize(v_i_2693_);
lean_dec(v_i_2693_);
v_res_2704_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(v_useAfter_boxed_2700_, v_a_2689_, v___y_2690_, v___x_2765__boxed_2701_, v_sz_boxed_2702_, v_i_boxed_2703_, v_bs_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_diffInteractiveGoals(uint8_t v_useAfter_2705_, lean_object* v_info_2706_, lean_object* v_igs_u2081_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v___x_2713_; lean_object* v___x_2714_; uint8_t v___x_2715_; lean_object* v___y_2717_; 
v___x_2713_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2710_);
v___x_2714_ = l___private_Lean_Widget_Diff_0__Lean_Widget_showTacticDiff;
v___x_2715_ = l_Lean_Option_get___at___00Lean_Widget_diffInteractiveGoals_spec__0(v___x_2713_, v___x_2714_);
lean_dec_ref(v___x_2713_);
if (v___x_2715_ == 0)
{
lean_object* v___x_2749_; 
lean_dec_ref(v_info_2706_);
v___x_2749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2749_, 0, v_igs_u2081_2707_);
return v___x_2749_;
}
else
{
if (v_useAfter_2705_ == 0)
{
lean_object* v_goalsAfter_2750_; 
v_goalsAfter_2750_ = lean_ctor_get(v_info_2706_, 4);
lean_inc(v_goalsAfter_2750_);
v___y_2717_ = v_goalsAfter_2750_;
goto v___jp_2716_;
}
else
{
lean_object* v_goalsBefore_2751_; 
v_goalsBefore_2751_ = lean_ctor_get(v_info_2706_, 2);
lean_inc(v_goalsBefore_2751_);
v___y_2717_ = v_goalsBefore_2751_;
goto v___jp_2716_;
}
}
v___jp_2716_:
{
lean_object* v_goalsBefore_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
v_goalsBefore_2718_ = lean_ctor_get(v_info_2706_, 2);
lean_inc(v_goalsBefore_2718_);
lean_dec_ref(v_info_2706_);
v___x_2719_ = lean_box(1);
v___x_2720_ = l_List_foldlM___at___00Lean_Widget_diffInteractiveGoals_spec__1(v___x_2719_, v_goalsBefore_2718_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_);
if (lean_ptr_tag(v___x_2720_) == 0)
{
lean_object* v_a_2721_; size_t v_sz_2722_; size_t v___x_2723_; lean_object* v___x_2724_; 
v_a_2721_ = lean_ctor_get(v___x_2720_, 0);
lean_inc(v_a_2721_);
lean_dec_ref_known(v___x_2720_, 1);
v_sz_2722_ = lean_array_size(v_igs_u2081_2707_);
v___x_2723_ = ((size_t)0ULL);
v___x_2724_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_diffInteractiveGoals_spec__7(v_useAfter_2705_, v_a_2721_, v___y_2717_, v___x_2715_, v_sz_2722_, v___x_2723_, v_igs_u2081_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_);
if (lean_ptr_tag(v___x_2724_) == 0)
{
lean_object* v_a_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2732_; 
v_a_2725_ = lean_ctor_get(v___x_2724_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___x_2724_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2727_ = v___x_2724_;
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_a_2725_);
lean_dec(v___x_2724_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___x_2730_; 
if (v_isShared_2728_ == 0)
{
v___x_2730_ = v___x_2727_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v_a_2725_);
v___x_2730_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
return v___x_2730_;
}
}
}
else
{
lean_object* v_a_2733_; lean_object* v___x_2735_; uint8_t v_isShared_2736_; uint8_t v_isSharedCheck_2740_; 
v_a_2733_ = lean_ctor_get(v___x_2724_, 0);
v_isSharedCheck_2740_ = !lean_is_exclusive(v___x_2724_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2735_ = v___x_2724_;
v_isShared_2736_ = v_isSharedCheck_2740_;
goto v_resetjp_2734_;
}
else
{
lean_inc(v_a_2733_);
lean_dec(v___x_2724_);
v___x_2735_ = lean_box(0);
v_isShared_2736_ = v_isSharedCheck_2740_;
goto v_resetjp_2734_;
}
v_resetjp_2734_:
{
lean_object* v___x_2738_; 
if (v_isShared_2736_ == 0)
{
v___x_2738_ = v___x_2735_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v_a_2733_);
v___x_2738_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
return v___x_2738_;
}
}
}
}
else
{
lean_object* v_a_2741_; lean_object* v___x_2743_; uint8_t v_isShared_2744_; uint8_t v_isSharedCheck_2748_; 
lean_dec(v___y_2717_);
lean_dec_ref(v_igs_u2081_2707_);
v_a_2741_ = lean_ctor_get(v___x_2720_, 0);
v_isSharedCheck_2748_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2748_ == 0)
{
v___x_2743_ = v___x_2720_;
v_isShared_2744_ = v_isSharedCheck_2748_;
goto v_resetjp_2742_;
}
else
{
lean_inc(v_a_2741_);
lean_dec(v___x_2720_);
v___x_2743_ = lean_box(0);
v_isShared_2744_ = v_isSharedCheck_2748_;
goto v_resetjp_2742_;
}
v_resetjp_2742_:
{
lean_object* v___x_2746_; 
if (v_isShared_2744_ == 0)
{
v___x_2746_ = v___x_2743_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v_a_2741_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_diffInteractiveGoals___boxed(lean_object* v_useAfter_2752_, lean_object* v_info_2753_, lean_object* v_igs_u2081_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_){
_start:
{
uint8_t v_useAfter_boxed_2760_; lean_object* v_res_2761_; 
v_useAfter_boxed_2760_ = lean_unbox(v_useAfter_2752_);
v_res_2761_ = l_Lean_Widget_diffInteractiveGoals(v_useAfter_boxed_2760_, v_info_2753_, v_igs_u2081_2754_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_);
lean_dec(v_a_2758_);
lean_dec_ref(v_a_2757_);
lean_dec(v_a_2756_);
lean_dec_ref(v_a_2755_);
return v_res_2761_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2(lean_object* v_00_u03b4_2762_, lean_object* v_t_2763_, lean_object* v_k_2764_){
_start:
{
lean_object* v___x_2765_; 
v___x_2765_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___redArg(v_t_2763_, v_k_2764_);
return v___x_2765_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2___boxed(lean_object* v_00_u03b4_2766_, lean_object* v_t_2767_, lean_object* v_k_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Widget_diffInteractiveGoals_spec__2(v_00_u03b4_2766_, v_t_2767_, v_k_2768_);
lean_dec(v_k_2768_);
lean_dec(v_t_2767_);
return v_res_2769_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3(lean_object* v_00_u03b2_2770_, lean_object* v_k_2771_, lean_object* v_t_2772_){
_start:
{
uint8_t v___x_2773_; 
v___x_2773_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___redArg(v_k_2771_, v_t_2772_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3___boxed(lean_object* v_00_u03b2_2774_, lean_object* v_k_2775_, lean_object* v_t_2776_){
_start:
{
uint8_t v_res_2777_; lean_object* v_r_2778_; 
v_res_2777_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_diffInteractiveGoals_spec__3(v_00_u03b2_2774_, v_k_2775_, v_t_2776_);
lean_dec(v_t_2776_);
lean_dec(v_k_2775_);
v_r_2778_ = lean_box(v_res_2777_);
return v_r_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6(lean_object* v_00_u03b1_2779_, lean_object* v_lctx_2780_, lean_object* v_localInsts_2781_, lean_object* v_x_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_){
_start:
{
lean_object* v___x_2788_; 
v___x_2788_ = l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___redArg(v_lctx_2780_, v_localInsts_2781_, v_x_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_);
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6___boxed(lean_object* v_00_u03b1_2789_, lean_object* v_lctx_2790_, lean_object* v_localInsts_2791_, lean_object* v_x_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_){
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l_Lean_Meta_withLCtx___at___00Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6_spec__6(v_00_u03b1_2789_, v_lctx_2790_, v_localInsts_2791_, v_x_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_);
lean_dec(v___y_2796_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2794_);
lean_dec_ref(v___y_2793_);
return v_res_2798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6(lean_object* v_00_u03b1_2799_, lean_object* v_goal_2800_, lean_object* v_action_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
lean_object* v___x_2807_; 
v___x_2807_ = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___redArg(v_goal_2800_, v_action_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_);
return v___x_2807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6___boxed(lean_object* v_00_u03b1_2808_, lean_object* v_goal_2809_, lean_object* v_action_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_){
_start:
{
lean_object* v_res_2816_; 
v_res_2816_ = l_Lean_Widget_withGoalCtx___at___00Lean_Widget_diffInteractiveGoals_spec__6(v_00_u03b1_2808_, v_goal_2809_, v_action_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_);
lean_dec(v___y_2814_);
lean_dec_ref(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec_ref(v___y_2811_);
return v_res_2816_;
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
res = l___private_Lean_Widget_Diff_0__Lean_Widget_initFn_00___x40_Lean_Widget_Diff_2925400476____hygCtx___hyg_4_();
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
