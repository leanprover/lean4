// Lean compiler output
// Module: Lean.PrettyPrinter.Delaborator.SubExpr
// Imports: public import Lean.SubExpr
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
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_push(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushNaryArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Meta_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_SubExpr_Pos_pushNaryFn(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_binderInfo(lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_SubExpr_Pos_maxChildren;
extern lean_object* l_Lean_SubExpr_Pos_typeCoord;
lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Options_mergeBy(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.PrettyPrinter.Delaborator.SubExpr"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Lean.PrettyPrinter.Delaborator.SubExpr.withProj"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "Lean.PrettyPrinter.Delaborator.SubExpr.withMDataExpr"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "Lean.PrettyPrinter.Delaborator.SubExpr.withLetVarType"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Lean.PrettyPrinter.Delaborator.SubExpr.withLetValue"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "Lean.PrettyPrinter.Delaborator.SubExpr.withLetBody"};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_next(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___closed__0 = (const lean_object*)&l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0(lean_object* v_o_4_, lean_object* v_k_5_, lean_object* v_v_6_){
_start:
{
lean_object* v_map_7_; uint8_t v_hasTrace_8_; lean_object* v___x_10_; uint8_t v_isShared_11_; uint8_t v_isSharedCheck_21_; 
v_map_7_ = lean_ctor_get(v_o_4_, 0);
v_hasTrace_8_ = lean_ctor_get_uint8(v_o_4_, sizeof(void*)*1);
v_isSharedCheck_21_ = !lean_is_exclusive(v_o_4_);
if (v_isSharedCheck_21_ == 0)
{
v___x_10_ = v_o_4_;
v_isShared_11_ = v_isSharedCheck_21_;
goto v_resetjp_9_;
}
else
{
lean_inc(v_map_7_);
lean_dec(v_o_4_);
v___x_10_ = lean_box(0);
v_isShared_11_ = v_isSharedCheck_21_;
goto v_resetjp_9_;
}
v_resetjp_9_:
{
lean_object* v___x_12_; 
lean_inc(v_k_5_);
v___x_12_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_5_, v_v_6_, v_map_7_);
if (v_hasTrace_8_ == 0)
{
lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___x_16_; 
v___x_13_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0___closed__1));
v___x_14_ = l_Lean_Name_isPrefixOf(v___x_13_, v_k_5_);
lean_dec(v_k_5_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 0, v___x_12_);
v___x_16_ = v___x_10_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_17_; 
v_reuseFailAlloc_17_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_17_, 0, v___x_12_);
v___x_16_ = v_reuseFailAlloc_17_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
lean_ctor_set_uint8(v___x_16_, sizeof(void*)*1, v___x_14_);
return v___x_16_;
}
}
else
{
lean_object* v___x_19_; 
lean_dec(v_k_5_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 0, v___x_12_);
v___x_19_ = v___x_10_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_20_; 
v_reuseFailAlloc_20_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_20_, 0, v___x_12_);
lean_ctor_set_uint8(v_reuseFailAlloc_20_, sizeof(void*)*1, v_hasTrace_8_);
v___x_19_ = v_reuseFailAlloc_20_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
return v___x_19_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(lean_object* v_k_22_, lean_object* v_v_23_, lean_object* v_t_24_){
_start:
{
if (!lean_is_scalar(v_t_24_))
{
lean_object* v_size_25_; lean_object* v_k_26_; lean_object* v_v_27_; lean_object* v_l_28_; lean_object* v_r_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_292_; 
v_size_25_ = lean_ctor_get(v_t_24_, 0);
v_k_26_ = lean_ctor_get(v_t_24_, 1);
v_v_27_ = lean_ctor_get(v_t_24_, 2);
v_l_28_ = lean_ctor_get(v_t_24_, 3);
v_r_29_ = lean_ctor_get(v_t_24_, 4);
v_isSharedCheck_292_ = !lean_is_exclusive(v_t_24_);
if (v_isSharedCheck_292_ == 0)
{
v___x_31_ = v_t_24_;
v_isShared_32_ = v_isSharedCheck_292_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_r_29_);
lean_inc(v_l_28_);
lean_inc(v_v_27_);
lean_inc(v_k_26_);
lean_inc(v_size_25_);
lean_dec(v_t_24_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_292_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
uint8_t v___x_33_; 
v___x_33_ = lean_nat_dec_lt(v_k_22_, v_k_26_);
if (v___x_33_ == 0)
{
uint8_t v___x_34_; 
v___x_34_ = lean_nat_dec_eq(v_k_22_, v_k_26_);
if (v___x_34_ == 0)
{
lean_object* v_impl_35_; lean_object* v___x_36_; 
lean_dec(v_size_25_);
v_impl_35_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_k_22_, v_v_23_, v_r_29_);
v___x_36_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_28_))
{
lean_object* v_size_37_; lean_object* v_size_38_; lean_object* v_k_39_; lean_object* v_v_40_; lean_object* v_l_41_; lean_object* v_r_42_; lean_object* v___x_43_; lean_object* v___x_44_; uint8_t v___x_45_; 
v_size_37_ = lean_ctor_get(v_l_28_, 0);
v_size_38_ = lean_ctor_get(v_impl_35_, 0);
v_k_39_ = lean_ctor_get(v_impl_35_, 1);
v_v_40_ = lean_ctor_get(v_impl_35_, 2);
v_l_41_ = lean_ctor_get(v_impl_35_, 3);
lean_inc(v_l_41_);
v_r_42_ = lean_ctor_get(v_impl_35_, 4);
v___x_43_ = lean_unsigned_to_nat(3u);
v___x_44_ = lean_nat_mul(v___x_43_, v_size_37_);
v___x_45_ = lean_nat_dec_lt(v___x_44_, v_size_38_);
lean_dec(v___x_44_);
if (v___x_45_ == 0)
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_49_; 
lean_dec(v_l_41_);
v___x_46_ = lean_nat_add(v___x_36_, v_size_37_);
v___x_47_ = lean_nat_add(v___x_46_, v_size_38_);
lean_dec(v___x_46_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_impl_35_);
lean_ctor_set(v___x_31_, 0, v___x_47_);
v___x_49_ = v___x_31_;
goto v_reusejp_48_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v___x_47_);
lean_ctor_set(v_reuseFailAlloc_50_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_50_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_50_, 3, v_l_28_);
lean_ctor_set(v_reuseFailAlloc_50_, 4, v_impl_35_);
v___x_49_ = v_reuseFailAlloc_50_;
goto v_reusejp_48_;
}
v_reusejp_48_:
{
return v___x_49_;
}
}
else
{
lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_105_; 
lean_inc(v_r_42_);
lean_inc(v_v_40_);
lean_inc(v_k_39_);
lean_inc(v_size_38_);
v_isSharedCheck_105_ = !lean_is_exclusive(v_impl_35_);
if (v_isSharedCheck_105_ == 0)
{
lean_object* v_unused_106_; lean_object* v_unused_107_; lean_object* v_unused_108_; lean_object* v_unused_109_; lean_object* v_unused_110_; 
v_unused_106_ = lean_ctor_get(v_impl_35_, 4);
lean_dec(v_unused_106_);
v_unused_107_ = lean_ctor_get(v_impl_35_, 3);
lean_dec(v_unused_107_);
v_unused_108_ = lean_ctor_get(v_impl_35_, 2);
lean_dec(v_unused_108_);
v_unused_109_ = lean_ctor_get(v_impl_35_, 1);
lean_dec(v_unused_109_);
v_unused_110_ = lean_ctor_get(v_impl_35_, 0);
lean_dec(v_unused_110_);
v___x_52_ = v_impl_35_;
v_isShared_53_ = v_isSharedCheck_105_;
goto v_resetjp_51_;
}
else
{
lean_dec(v_impl_35_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_105_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v_size_54_; lean_object* v_k_55_; lean_object* v_v_56_; lean_object* v_l_57_; lean_object* v_r_58_; lean_object* v_size_59_; lean_object* v___x_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v_size_54_ = lean_ctor_get(v_l_41_, 0);
v_k_55_ = lean_ctor_get(v_l_41_, 1);
v_v_56_ = lean_ctor_get(v_l_41_, 2);
v_l_57_ = lean_ctor_get(v_l_41_, 3);
v_r_58_ = lean_ctor_get(v_l_41_, 4);
v_size_59_ = lean_ctor_get(v_r_42_, 0);
v___x_60_ = lean_unsigned_to_nat(2u);
v___x_61_ = lean_nat_mul(v___x_60_, v_size_59_);
v___x_62_ = lean_nat_dec_lt(v_size_54_, v___x_61_);
lean_dec(v___x_61_);
if (v___x_62_ == 0)
{
lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_90_; 
lean_inc(v_r_58_);
lean_inc(v_l_57_);
lean_inc(v_v_56_);
lean_inc(v_k_55_);
v_isSharedCheck_90_ = !lean_is_exclusive(v_l_41_);
if (v_isSharedCheck_90_ == 0)
{
lean_object* v_unused_91_; lean_object* v_unused_92_; lean_object* v_unused_93_; lean_object* v_unused_94_; lean_object* v_unused_95_; 
v_unused_91_ = lean_ctor_get(v_l_41_, 4);
lean_dec(v_unused_91_);
v_unused_92_ = lean_ctor_get(v_l_41_, 3);
lean_dec(v_unused_92_);
v_unused_93_ = lean_ctor_get(v_l_41_, 2);
lean_dec(v_unused_93_);
v_unused_94_ = lean_ctor_get(v_l_41_, 1);
lean_dec(v_unused_94_);
v_unused_95_ = lean_ctor_get(v_l_41_, 0);
lean_dec(v_unused_95_);
v___x_64_ = v_l_41_;
v_isShared_65_ = v_isSharedCheck_90_;
goto v_resetjp_63_;
}
else
{
lean_dec(v_l_41_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_90_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___y_69_; lean_object* v___y_70_; lean_object* v___y_71_; lean_object* v___y_80_; 
v___x_66_ = lean_nat_add(v___x_36_, v_size_37_);
v___x_67_ = lean_nat_add(v___x_66_, v_size_38_);
lean_dec(v_size_38_);
if (!lean_is_scalar(v_l_57_))
{
lean_object* v_size_88_; 
v_size_88_ = lean_ctor_get(v_l_57_, 0);
lean_inc(v_size_88_);
v___y_80_ = v_size_88_;
goto v___jp_79_;
}
else
{
lean_object* v___x_89_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v___y_80_ = v___x_89_;
goto v___jp_79_;
}
v___jp_68_:
{
lean_object* v___x_72_; lean_object* v___x_74_; 
v___x_72_ = lean_nat_add(v___y_69_, v___y_71_);
lean_dec(v___y_71_);
lean_dec(v___y_69_);
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 4, v_r_42_);
lean_ctor_set(v___x_64_, 3, v_r_58_);
lean_ctor_set(v___x_64_, 2, v_v_40_);
lean_ctor_set(v___x_64_, 1, v_k_39_);
lean_ctor_set(v___x_64_, 0, v___x_72_);
v___x_74_ = v___x_64_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_72_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v_k_39_);
lean_ctor_set(v_reuseFailAlloc_78_, 2, v_v_40_);
lean_ctor_set(v_reuseFailAlloc_78_, 3, v_r_58_);
lean_ctor_set(v_reuseFailAlloc_78_, 4, v_r_42_);
v___x_74_ = v_reuseFailAlloc_78_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
lean_object* v___x_76_; 
if (v_isShared_53_ == 0)
{
lean_ctor_set(v___x_52_, 4, v___x_74_);
lean_ctor_set(v___x_52_, 3, v___y_70_);
lean_ctor_set(v___x_52_, 2, v_v_56_);
lean_ctor_set(v___x_52_, 1, v_k_55_);
lean_ctor_set(v___x_52_, 0, v___x_67_);
v___x_76_ = v___x_52_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v___x_67_);
lean_ctor_set(v_reuseFailAlloc_77_, 1, v_k_55_);
lean_ctor_set(v_reuseFailAlloc_77_, 2, v_v_56_);
lean_ctor_set(v_reuseFailAlloc_77_, 3, v___y_70_);
lean_ctor_set(v_reuseFailAlloc_77_, 4, v___x_74_);
v___x_76_ = v_reuseFailAlloc_77_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
return v___x_76_;
}
}
}
v___jp_79_:
{
lean_object* v___x_81_; lean_object* v___x_83_; 
v___x_81_ = lean_nat_add(v___x_66_, v___y_80_);
lean_dec(v___y_80_);
lean_dec(v___x_66_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_l_57_);
lean_ctor_set(v___x_31_, 0, v___x_81_);
v___x_83_ = v___x_31_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_87_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_87_, 3, v_l_28_);
lean_ctor_set(v_reuseFailAlloc_87_, 4, v_l_57_);
v___x_83_ = v_reuseFailAlloc_87_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
lean_object* v___x_84_; 
v___x_84_ = lean_nat_add(v___x_36_, v_size_59_);
if (!lean_is_scalar(v_r_58_))
{
lean_object* v_size_85_; 
v_size_85_ = lean_ctor_get(v_r_58_, 0);
lean_inc(v_size_85_);
v___y_69_ = v___x_84_;
v___y_70_ = v___x_83_;
v___y_71_ = v_size_85_;
goto v___jp_68_;
}
else
{
lean_object* v___x_86_; 
v___x_86_ = lean_unsigned_to_nat(0u);
v___y_69_ = v___x_84_;
v___y_70_ = v___x_83_;
v___y_71_ = v___x_86_;
goto v___jp_68_;
}
}
}
}
}
else
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_100_; 
v___x_96_ = lean_nat_add(v___x_36_, v_size_37_);
v___x_97_ = lean_nat_add(v___x_96_, v_size_38_);
lean_dec(v_size_38_);
v___x_98_ = lean_nat_add(v___x_96_, v_size_54_);
lean_dec(v___x_96_);
if (v_isShared_53_ == 0)
{
lean_ctor_set(v___x_52_, 4, v_l_41_);
lean_ctor_set(v___x_52_, 3, v_l_28_);
lean_ctor_set(v___x_52_, 2, v_v_27_);
lean_ctor_set(v___x_52_, 1, v_k_26_);
lean_ctor_set(v___x_52_, 0, v___x_98_);
v___x_100_ = v___x_52_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v___x_98_);
lean_ctor_set(v_reuseFailAlloc_104_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_104_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_104_, 3, v_l_28_);
lean_ctor_set(v_reuseFailAlloc_104_, 4, v_l_41_);
v___x_100_ = v_reuseFailAlloc_104_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
lean_object* v___x_102_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_r_42_);
lean_ctor_set(v___x_31_, 3, v___x_100_);
lean_ctor_set(v___x_31_, 2, v_v_40_);
lean_ctor_set(v___x_31_, 1, v_k_39_);
lean_ctor_set(v___x_31_, 0, v___x_97_);
v___x_102_ = v___x_31_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_97_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v_k_39_);
lean_ctor_set(v_reuseFailAlloc_103_, 2, v_v_40_);
lean_ctor_set(v_reuseFailAlloc_103_, 3, v___x_100_);
lean_ctor_set(v_reuseFailAlloc_103_, 4, v_r_42_);
v___x_102_ = v_reuseFailAlloc_103_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
return v___x_102_;
}
}
}
}
}
}
else
{
lean_object* v_l_111_; 
v_l_111_ = lean_ctor_get(v_impl_35_, 3);
lean_inc(v_l_111_);
if (!lean_is_scalar(v_l_111_))
{
lean_object* v_r_112_; lean_object* v_k_113_; lean_object* v_v_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_137_; 
v_r_112_ = lean_ctor_get(v_impl_35_, 4);
v_k_113_ = lean_ctor_get(v_impl_35_, 1);
v_v_114_ = lean_ctor_get(v_impl_35_, 2);
v_isSharedCheck_137_ = !lean_is_exclusive(v_impl_35_);
if (v_isSharedCheck_137_ == 0)
{
lean_object* v_unused_138_; lean_object* v_unused_139_; 
v_unused_138_ = lean_ctor_get(v_impl_35_, 3);
lean_dec(v_unused_138_);
v_unused_139_ = lean_ctor_get(v_impl_35_, 0);
lean_dec(v_unused_139_);
v___x_116_ = v_impl_35_;
v_isShared_117_ = v_isSharedCheck_137_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_r_112_);
lean_inc(v_v_114_);
lean_inc(v_k_113_);
lean_dec(v_impl_35_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_137_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v_k_118_; lean_object* v_v_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_133_; 
v_k_118_ = lean_ctor_get(v_l_111_, 1);
v_v_119_ = lean_ctor_get(v_l_111_, 2);
v_isSharedCheck_133_ = !lean_is_exclusive(v_l_111_);
if (v_isSharedCheck_133_ == 0)
{
lean_object* v_unused_134_; lean_object* v_unused_135_; lean_object* v_unused_136_; 
v_unused_134_ = lean_ctor_get(v_l_111_, 4);
lean_dec(v_unused_134_);
v_unused_135_ = lean_ctor_get(v_l_111_, 3);
lean_dec(v_unused_135_);
v_unused_136_ = lean_ctor_get(v_l_111_, 0);
lean_dec(v_unused_136_);
v___x_121_ = v_l_111_;
v_isShared_122_ = v_isSharedCheck_133_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_v_119_);
lean_inc(v_k_118_);
lean_dec(v_l_111_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_133_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v___x_123_; lean_object* v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_112_, 2);
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 4, v_r_112_);
lean_ctor_set(v___x_121_, 3, v_r_112_);
lean_ctor_set(v___x_121_, 2, v_v_27_);
lean_ctor_set(v___x_121_, 1, v_k_26_);
lean_ctor_set(v___x_121_, 0, v___x_36_);
v___x_125_ = v___x_121_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_132_, 3, v_r_112_);
lean_ctor_set(v_reuseFailAlloc_132_, 4, v_r_112_);
v___x_125_ = v_reuseFailAlloc_132_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_127_; 
lean_inc(v_r_112_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 3, v_r_112_);
lean_ctor_set(v___x_116_, 0, v___x_36_);
v___x_127_ = v___x_116_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_k_113_);
lean_ctor_set(v_reuseFailAlloc_131_, 2, v_v_114_);
lean_ctor_set(v_reuseFailAlloc_131_, 3, v_r_112_);
lean_ctor_set(v_reuseFailAlloc_131_, 4, v_r_112_);
v___x_127_ = v_reuseFailAlloc_131_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_129_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_127_);
lean_ctor_set(v___x_31_, 3, v___x_125_);
lean_ctor_set(v___x_31_, 2, v_v_119_);
lean_ctor_set(v___x_31_, 1, v_k_118_);
lean_ctor_set(v___x_31_, 0, v___x_123_);
v___x_129_ = v___x_31_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_k_118_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v_v_119_);
lean_ctor_set(v_reuseFailAlloc_130_, 3, v___x_125_);
lean_ctor_set(v_reuseFailAlloc_130_, 4, v___x_127_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
return v___x_129_;
}
}
}
}
}
}
else
{
lean_object* v_r_140_; 
v_r_140_ = lean_ctor_get(v_impl_35_, 4);
lean_inc(v_r_140_);
if (!lean_is_scalar(v_r_140_))
{
lean_object* v_k_141_; lean_object* v_v_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_153_; 
v_k_141_ = lean_ctor_get(v_impl_35_, 1);
v_v_142_ = lean_ctor_get(v_impl_35_, 2);
v_isSharedCheck_153_ = !lean_is_exclusive(v_impl_35_);
if (v_isSharedCheck_153_ == 0)
{
lean_object* v_unused_154_; lean_object* v_unused_155_; lean_object* v_unused_156_; 
v_unused_154_ = lean_ctor_get(v_impl_35_, 4);
lean_dec(v_unused_154_);
v_unused_155_ = lean_ctor_get(v_impl_35_, 3);
lean_dec(v_unused_155_);
v_unused_156_ = lean_ctor_get(v_impl_35_, 0);
lean_dec(v_unused_156_);
v___x_144_ = v_impl_35_;
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_v_142_);
lean_inc(v_k_141_);
lean_dec(v_impl_35_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_146_ = lean_unsigned_to_nat(3u);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_l_111_);
lean_ctor_set(v___x_144_, 2, v_v_27_);
lean_ctor_set(v___x_144_, 1, v_k_26_);
lean_ctor_set(v___x_144_, 0, v___x_36_);
v___x_148_ = v___x_144_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_152_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_152_, 3, v_l_111_);
lean_ctor_set(v_reuseFailAlloc_152_, 4, v_l_111_);
v___x_148_ = v_reuseFailAlloc_152_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v___x_150_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_r_140_);
lean_ctor_set(v___x_31_, 3, v___x_148_);
lean_ctor_set(v___x_31_, 2, v_v_142_);
lean_ctor_set(v___x_31_, 1, v_k_141_);
lean_ctor_set(v___x_31_, 0, v___x_146_);
v___x_150_ = v___x_31_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_146_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_k_141_);
lean_ctor_set(v_reuseFailAlloc_151_, 2, v_v_142_);
lean_ctor_set(v_reuseFailAlloc_151_, 3, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_151_, 4, v_r_140_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
}
else
{
lean_object* v___x_157_; lean_object* v___x_159_; 
v___x_157_ = lean_unsigned_to_nat(2u);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_impl_35_);
lean_ctor_set(v___x_31_, 3, v_r_140_);
lean_ctor_set(v___x_31_, 0, v___x_157_);
v___x_159_ = v___x_31_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_160_, 3, v_r_140_);
lean_ctor_set(v_reuseFailAlloc_160_, 4, v_impl_35_);
v___x_159_ = v_reuseFailAlloc_160_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
return v___x_159_;
}
}
}
}
}
else
{
lean_object* v___x_162_; 
lean_dec(v_v_27_);
lean_dec(v_k_26_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 2, v_v_23_);
lean_ctor_set(v___x_31_, 1, v_k_22_);
v___x_162_ = v___x_31_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_size_25_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_k_22_);
lean_ctor_set(v_reuseFailAlloc_163_, 2, v_v_23_);
lean_ctor_set(v_reuseFailAlloc_163_, 3, v_l_28_);
lean_ctor_set(v_reuseFailAlloc_163_, 4, v_r_29_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
else
{
lean_object* v_impl_164_; lean_object* v___x_165_; 
lean_dec(v_size_25_);
v_impl_164_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_k_22_, v_v_23_, v_l_28_);
v___x_165_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_29_))
{
lean_object* v_size_166_; lean_object* v_size_167_; lean_object* v_k_168_; lean_object* v_v_169_; lean_object* v_l_170_; lean_object* v_r_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v_size_166_ = lean_ctor_get(v_r_29_, 0);
v_size_167_ = lean_ctor_get(v_impl_164_, 0);
v_k_168_ = lean_ctor_get(v_impl_164_, 1);
v_v_169_ = lean_ctor_get(v_impl_164_, 2);
v_l_170_ = lean_ctor_get(v_impl_164_, 3);
v_r_171_ = lean_ctor_get(v_impl_164_, 4);
lean_inc(v_r_171_);
v___x_172_ = lean_unsigned_to_nat(3u);
v___x_173_ = lean_nat_mul(v___x_172_, v_size_166_);
v___x_174_ = lean_nat_dec_lt(v___x_173_, v_size_167_);
lean_dec(v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_178_; 
lean_dec(v_r_171_);
v___x_175_ = lean_nat_add(v___x_165_, v_size_167_);
v___x_176_ = lean_nat_add(v___x_175_, v_size_166_);
lean_dec(v___x_175_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 3, v_impl_164_);
lean_ctor_set(v___x_31_, 0, v___x_176_);
v___x_178_ = v___x_31_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_176_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_179_, 3, v_impl_164_);
lean_ctor_set(v_reuseFailAlloc_179_, 4, v_r_29_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
else
{
lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_236_; 
lean_inc(v_l_170_);
lean_inc(v_v_169_);
lean_inc(v_k_168_);
lean_inc(v_size_167_);
v_isSharedCheck_236_ = !lean_is_exclusive(v_impl_164_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; lean_object* v_unused_238_; lean_object* v_unused_239_; lean_object* v_unused_240_; lean_object* v_unused_241_; 
v_unused_237_ = lean_ctor_get(v_impl_164_, 4);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_impl_164_, 3);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_impl_164_, 2);
lean_dec(v_unused_239_);
v_unused_240_ = lean_ctor_get(v_impl_164_, 1);
lean_dec(v_unused_240_);
v_unused_241_ = lean_ctor_get(v_impl_164_, 0);
lean_dec(v_unused_241_);
v___x_181_ = v_impl_164_;
v_isShared_182_ = v_isSharedCheck_236_;
goto v_resetjp_180_;
}
else
{
lean_dec(v_impl_164_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_236_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v_size_183_; lean_object* v_size_184_; lean_object* v_k_185_; lean_object* v_v_186_; lean_object* v_l_187_; lean_object* v_r_188_; lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v_size_183_ = lean_ctor_get(v_l_170_, 0);
v_size_184_ = lean_ctor_get(v_r_171_, 0);
v_k_185_ = lean_ctor_get(v_r_171_, 1);
v_v_186_ = lean_ctor_get(v_r_171_, 2);
v_l_187_ = lean_ctor_get(v_r_171_, 3);
v_r_188_ = lean_ctor_get(v_r_171_, 4);
v___x_189_ = lean_unsigned_to_nat(2u);
v___x_190_ = lean_nat_mul(v___x_189_, v_size_183_);
v___x_191_ = lean_nat_dec_lt(v_size_184_, v___x_190_);
lean_dec(v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_220_; 
lean_inc(v_r_188_);
lean_inc(v_l_187_);
lean_inc(v_v_186_);
lean_inc(v_k_185_);
v_isSharedCheck_220_ = !lean_is_exclusive(v_r_171_);
if (v_isSharedCheck_220_ == 0)
{
lean_object* v_unused_221_; lean_object* v_unused_222_; lean_object* v_unused_223_; lean_object* v_unused_224_; lean_object* v_unused_225_; 
v_unused_221_ = lean_ctor_get(v_r_171_, 4);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_r_171_, 3);
lean_dec(v_unused_222_);
v_unused_223_ = lean_ctor_get(v_r_171_, 2);
lean_dec(v_unused_223_);
v_unused_224_ = lean_ctor_get(v_r_171_, 1);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_r_171_, 0);
lean_dec(v_unused_225_);
v___x_193_ = v_r_171_;
v_isShared_194_ = v_isSharedCheck_220_;
goto v_resetjp_192_;
}
else
{
lean_dec(v_r_171_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_220_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___x_208_; lean_object* v___y_210_; 
v___x_195_ = lean_nat_add(v___x_165_, v_size_167_);
lean_dec(v_size_167_);
v___x_196_ = lean_nat_add(v___x_195_, v_size_166_);
lean_dec(v___x_195_);
v___x_208_ = lean_nat_add(v___x_165_, v_size_183_);
if (!lean_is_scalar(v_l_187_))
{
lean_object* v_size_218_; 
v_size_218_ = lean_ctor_get(v_l_187_, 0);
lean_inc(v_size_218_);
v___y_210_ = v_size_218_;
goto v___jp_209_;
}
else
{
lean_object* v___x_219_; 
v___x_219_ = lean_unsigned_to_nat(0u);
v___y_210_ = v___x_219_;
goto v___jp_209_;
}
v___jp_197_:
{
lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_201_ = lean_nat_add(v___y_199_, v___y_200_);
lean_dec(v___y_200_);
lean_dec(v___y_199_);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 4, v_r_29_);
lean_ctor_set(v___x_193_, 3, v_r_188_);
lean_ctor_set(v___x_193_, 2, v_v_27_);
lean_ctor_set(v___x_193_, 1, v_k_26_);
lean_ctor_set(v___x_193_, 0, v___x_201_);
v___x_203_ = v___x_193_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_207_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_207_, 3, v_r_188_);
lean_ctor_set(v_reuseFailAlloc_207_, 4, v_r_29_);
v___x_203_ = v_reuseFailAlloc_207_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v___x_205_; 
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 4, v___x_203_);
lean_ctor_set(v___x_181_, 3, v___y_198_);
lean_ctor_set(v___x_181_, 2, v_v_186_);
lean_ctor_set(v___x_181_, 1, v_k_185_);
lean_ctor_set(v___x_181_, 0, v___x_196_);
v___x_205_ = v___x_181_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_k_185_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_v_186_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v___y_198_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
v___jp_209_:
{
lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_211_ = lean_nat_add(v___x_208_, v___y_210_);
lean_dec(v___y_210_);
lean_dec(v___x_208_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_l_187_);
lean_ctor_set(v___x_31_, 3, v_l_170_);
lean_ctor_set(v___x_31_, 2, v_v_169_);
lean_ctor_set(v___x_31_, 1, v_k_168_);
lean_ctor_set(v___x_31_, 0, v___x_211_);
v___x_213_ = v___x_31_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_k_168_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_v_169_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v_l_170_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v_l_187_);
v___x_213_ = v_reuseFailAlloc_217_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_214_; 
v___x_214_ = lean_nat_add(v___x_165_, v_size_166_);
if (!lean_is_scalar(v_r_188_))
{
lean_object* v_size_215_; 
v_size_215_ = lean_ctor_get(v_r_188_, 0);
lean_inc(v_size_215_);
v___y_198_ = v___x_213_;
v___y_199_ = v___x_214_;
v___y_200_ = v_size_215_;
goto v___jp_197_;
}
else
{
lean_object* v___x_216_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___y_198_ = v___x_213_;
v___y_199_ = v___x_214_;
v___y_200_ = v___x_216_;
goto v___jp_197_;
}
}
}
}
}
else
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
v___x_226_ = lean_nat_add(v___x_165_, v_size_167_);
lean_dec(v_size_167_);
v___x_227_ = lean_nat_add(v___x_226_, v_size_166_);
lean_dec(v___x_226_);
v___x_228_ = lean_nat_add(v___x_165_, v_size_166_);
v___x_229_ = lean_nat_add(v___x_228_, v_size_184_);
lean_dec(v___x_228_);
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 4, v_r_29_);
lean_ctor_set(v___x_181_, 3, v_r_171_);
lean_ctor_set(v___x_181_, 2, v_v_27_);
lean_ctor_set(v___x_181_, 1, v_k_26_);
lean_ctor_set(v___x_181_, 0, v___x_229_);
v___x_231_ = v___x_181_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v_r_171_);
lean_ctor_set(v_reuseFailAlloc_235_, 4, v_r_29_);
v___x_231_ = v_reuseFailAlloc_235_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_233_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_231_);
lean_ctor_set(v___x_31_, 3, v_l_170_);
lean_ctor_set(v___x_31_, 2, v_v_169_);
lean_ctor_set(v___x_31_, 1, v_k_168_);
lean_ctor_set(v___x_31_, 0, v___x_227_);
v___x_233_ = v___x_31_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_k_168_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_v_169_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_l_170_);
lean_ctor_set(v_reuseFailAlloc_234_, 4, v___x_231_);
v___x_233_ = v_reuseFailAlloc_234_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
return v___x_233_;
}
}
}
}
}
}
else
{
lean_object* v_l_242_; 
v_l_242_ = lean_ctor_get(v_impl_164_, 3);
if (!lean_is_scalar(v_l_242_))
{
lean_object* v_r_243_; lean_object* v_k_244_; lean_object* v_v_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_256_; 
lean_inc_ref(v_l_242_);
v_r_243_ = lean_ctor_get(v_impl_164_, 4);
v_k_244_ = lean_ctor_get(v_impl_164_, 1);
v_v_245_ = lean_ctor_get(v_impl_164_, 2);
v_isSharedCheck_256_ = !lean_is_exclusive(v_impl_164_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; lean_object* v_unused_258_; 
v_unused_257_ = lean_ctor_get(v_impl_164_, 3);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_impl_164_, 0);
lean_dec(v_unused_258_);
v___x_247_ = v_impl_164_;
v_isShared_248_ = v_isSharedCheck_256_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_r_243_);
lean_inc(v_v_245_);
lean_inc(v_k_244_);
lean_dec(v_impl_164_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_256_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_249_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_243_);
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 3, v_r_243_);
lean_ctor_set(v___x_247_, 2, v_v_27_);
lean_ctor_set(v___x_247_, 1, v_k_26_);
lean_ctor_set(v___x_247_, 0, v___x_165_);
v___x_251_ = v___x_247_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_165_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_r_243_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v_r_243_);
v___x_251_ = v_reuseFailAlloc_255_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
lean_object* v___x_253_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_251_);
lean_ctor_set(v___x_31_, 3, v_l_242_);
lean_ctor_set(v___x_31_, 2, v_v_245_);
lean_ctor_set(v___x_31_, 1, v_k_244_);
lean_ctor_set(v___x_31_, 0, v___x_249_);
v___x_253_ = v___x_31_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_249_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_k_244_);
lean_ctor_set(v_reuseFailAlloc_254_, 2, v_v_245_);
lean_ctor_set(v_reuseFailAlloc_254_, 3, v_l_242_);
lean_ctor_set(v_reuseFailAlloc_254_, 4, v___x_251_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
else
{
lean_object* v_r_259_; 
v_r_259_ = lean_ctor_get(v_impl_164_, 4);
lean_inc(v_r_259_);
if (!lean_is_scalar(v_r_259_))
{
lean_object* v_k_260_; lean_object* v_v_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_284_; 
lean_inc(v_l_242_);
v_k_260_ = lean_ctor_get(v_impl_164_, 1);
v_v_261_ = lean_ctor_get(v_impl_164_, 2);
v_isSharedCheck_284_ = !lean_is_exclusive(v_impl_164_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; lean_object* v_unused_286_; lean_object* v_unused_287_; 
v_unused_285_ = lean_ctor_get(v_impl_164_, 4);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_impl_164_, 3);
lean_dec(v_unused_286_);
v_unused_287_ = lean_ctor_get(v_impl_164_, 0);
lean_dec(v_unused_287_);
v___x_263_ = v_impl_164_;
v_isShared_264_ = v_isSharedCheck_284_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_v_261_);
lean_inc(v_k_260_);
lean_dec(v_impl_164_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_284_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v_k_265_; lean_object* v_v_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_280_; 
v_k_265_ = lean_ctor_get(v_r_259_, 1);
v_v_266_ = lean_ctor_get(v_r_259_, 2);
v_isSharedCheck_280_ = !lean_is_exclusive(v_r_259_);
if (v_isSharedCheck_280_ == 0)
{
lean_object* v_unused_281_; lean_object* v_unused_282_; lean_object* v_unused_283_; 
v_unused_281_ = lean_ctor_get(v_r_259_, 4);
lean_dec(v_unused_281_);
v_unused_282_ = lean_ctor_get(v_r_259_, 3);
lean_dec(v_unused_282_);
v_unused_283_ = lean_ctor_get(v_r_259_, 0);
lean_dec(v_unused_283_);
v___x_268_ = v_r_259_;
v_isShared_269_ = v_isSharedCheck_280_;
goto v_resetjp_267_;
}
else
{
lean_inc(v_v_266_);
lean_inc(v_k_265_);
lean_dec(v_r_259_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_280_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
lean_object* v___x_270_; lean_object* v___x_272_; 
v___x_270_ = lean_unsigned_to_nat(3u);
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 4, v_l_242_);
lean_ctor_set(v___x_268_, 3, v_l_242_);
lean_ctor_set(v___x_268_, 2, v_v_261_);
lean_ctor_set(v___x_268_, 1, v_k_260_);
lean_ctor_set(v___x_268_, 0, v___x_165_);
v___x_272_ = v___x_268_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_165_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_k_260_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v_v_261_);
lean_ctor_set(v_reuseFailAlloc_279_, 3, v_l_242_);
lean_ctor_set(v_reuseFailAlloc_279_, 4, v_l_242_);
v___x_272_ = v_reuseFailAlloc_279_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
lean_object* v___x_274_; 
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 4, v_l_242_);
lean_ctor_set(v___x_263_, 2, v_v_27_);
lean_ctor_set(v___x_263_, 1, v_k_26_);
lean_ctor_set(v___x_263_, 0, v___x_165_);
v___x_274_ = v___x_263_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_165_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_278_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_278_, 3, v_l_242_);
lean_ctor_set(v_reuseFailAlloc_278_, 4, v_l_242_);
v___x_274_ = v_reuseFailAlloc_278_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_276_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_274_);
lean_ctor_set(v___x_31_, 3, v___x_272_);
lean_ctor_set(v___x_31_, 2, v_v_266_);
lean_ctor_set(v___x_31_, 1, v_k_265_);
lean_ctor_set(v___x_31_, 0, v___x_270_);
v___x_276_ = v___x_31_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_k_265_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v_v_266_);
lean_ctor_set(v_reuseFailAlloc_277_, 3, v___x_272_);
lean_ctor_set(v_reuseFailAlloc_277_, 4, v___x_274_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
}
}
}
}
else
{
lean_object* v___x_288_; lean_object* v___x_290_; 
v___x_288_ = lean_unsigned_to_nat(2u);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_r_259_);
lean_ctor_set(v___x_31_, 3, v_impl_164_);
lean_ctor_set(v___x_31_, 0, v___x_288_);
v___x_290_ = v___x_31_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_291_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_291_, 3, v_impl_164_);
lean_ctor_set(v_reuseFailAlloc_291_, 4, v_r_259_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = lean_unsigned_to_nat(1u);
v___x_294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
lean_ctor_set(v___x_294_, 1, v_k_22_);
lean_ctor_set(v___x_294_, 2, v_v_23_);
lean_ctor_set(v___x_294_, 3, v_t_24_);
lean_ctor_set(v___x_294_, 4, v_t_24_);
return v___x_294_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(lean_object* v_t_295_, lean_object* v_k_296_){
_start:
{
if (!lean_is_scalar(v_t_295_))
{
lean_object* v_k_297_; lean_object* v_v_298_; lean_object* v_l_299_; lean_object* v_r_300_; uint8_t v___x_301_; 
v_k_297_ = lean_ctor_get(v_t_295_, 1);
v_v_298_ = lean_ctor_get(v_t_295_, 2);
v_l_299_ = lean_ctor_get(v_t_295_, 3);
v_r_300_ = lean_ctor_get(v_t_295_, 4);
v___x_301_ = lean_nat_dec_lt(v_k_296_, v_k_297_);
if (v___x_301_ == 0)
{
uint8_t v___x_302_; 
v___x_302_ = lean_nat_dec_eq(v_k_296_, v_k_297_);
if (v___x_302_ == 0)
{
v_t_295_ = v_r_300_;
goto _start;
}
else
{
lean_object* v___x_304_; 
lean_inc(v_v_298_);
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v_v_298_);
return v___x_304_;
}
}
else
{
v_t_295_ = v_l_299_;
goto _start;
}
}
else
{
lean_object* v___x_306_; 
v___x_306_ = lean_box(0);
return v___x_306_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg___boxed(lean_object* v_t_307_, lean_object* v_k_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(v_t_307_, v_k_308_);
lean_dec(v_k_308_);
lean_dec(v_t_307_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt(lean_object* v_optionsPerPos_310_, lean_object* v_pos_311_, lean_object* v_name_312_, lean_object* v_value_313_){
_start:
{
lean_object* v___y_315_; lean_object* v___x_318_; 
v___x_318_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(v_optionsPerPos_310_, v_pos_311_);
if (!lean_is_scalar(v___x_318_))
{
lean_object* v_val_320_; 
v_val_320_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_val_320_);
lean_dec_ref_known(v___x_318_, 1);
v___y_315_ = v_val_320_;
goto v___jp_314_;
}
else
{
lean_object* v___x_319_; 
v___x_319_ = l_Lean_Options_empty;
v___y_315_ = v___x_319_;
goto v___jp_314_;
}
v___jp_314_:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0(v___y_315_, v_name_312_, v_value_313_);
v___x_317_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_pos_311_, v___x_316_, v_optionsPerPos_310_);
return v___x_317_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1(lean_object* v_00_u03b2_321_, lean_object* v_k_322_, lean_object* v_v_323_, lean_object* v_t_324_, lean_object* v_hl_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_k_322_, v_v_323_, v_t_324_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2(lean_object* v_00_u03b4_327_, lean_object* v_t_328_, lean_object* v_k_329_){
_start:
{
lean_object* v___x_330_; 
v___x_330_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(v_t_328_, v_k_329_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___boxed(lean_object* v_00_u03b4_331_, lean_object* v_t_332_, lean_object* v_k_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2(v_00_u03b4_331_, v_t_332_, v_k_333_);
lean_dec(v_k_333_);
lean_dec(v_t_332_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(lean_object* v_b_u2082_335_, lean_object* v___f_336_, lean_object* v_x_337_){
_start:
{
if (!lean_is_scalar(v_x_337_))
{
lean_object* v_val_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_347_; 
v_val_339_ = lean_ctor_get(v_x_337_, 0);
v_isSharedCheck_347_ = !lean_is_exclusive(v_x_337_);
if (v_isSharedCheck_347_ == 0)
{
v___x_341_ = v_x_337_;
v_isShared_342_ = v_isSharedCheck_347_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_val_339_);
lean_dec(v_x_337_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_347_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_343_; lean_object* v___x_345_; 
v___x_343_ = l_Lean_Options_mergeBy(v___f_336_, v_val_339_, v_b_u2082_335_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v___x_343_);
v___x_345_ = v___x_341_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_343_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
}
else
{
lean_object* v___x_338_; 
lean_dec_ref(v___f_336_);
v___x_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_338_, 0, v_b_u2082_335_);
return v___x_338_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0(lean_object* v_x_348_, lean_object* v_x_349_, lean_object* v_dv_350_){
_start:
{
lean_inc_ref(v_dv_350_);
return v_dv_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0___boxed(lean_object* v_x_351_, lean_object* v_x_352_, lean_object* v_dv_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0(v_x_351_, v_x_352_, v_dv_353_);
lean_dec_ref(v_dv_353_);
lean_dec_ref(v_x_352_);
lean_dec(v_x_351_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(lean_object* v_b_u2082_356_, lean_object* v_k_357_, lean_object* v_t_358_){
_start:
{
lean_object* v___f_359_; 
v___f_359_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___closed__0));
if (!lean_is_scalar(v_t_358_))
{
lean_object* v_size_360_; lean_object* v_k_361_; lean_object* v_v_362_; lean_object* v_l_363_; lean_object* v_r_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_380_; 
v_size_360_ = lean_ctor_get(v_t_358_, 0);
v_k_361_ = lean_ctor_get(v_t_358_, 1);
v_v_362_ = lean_ctor_get(v_t_358_, 2);
v_l_363_ = lean_ctor_get(v_t_358_, 3);
v_r_364_ = lean_ctor_get(v_t_358_, 4);
v_isSharedCheck_380_ = !lean_is_exclusive(v_t_358_);
if (v_isSharedCheck_380_ == 0)
{
v___x_366_ = v_t_358_;
v_isShared_367_ = v_isSharedCheck_380_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_r_364_);
lean_inc(v_l_363_);
lean_inc(v_v_362_);
lean_inc(v_k_361_);
lean_inc(v_size_360_);
lean_dec(v_t_358_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_380_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
uint8_t v___x_368_; 
v___x_368_ = lean_nat_dec_lt(v_k_357_, v_k_361_);
if (v___x_368_ == 0)
{
uint8_t v___x_369_; 
v___x_369_ = lean_nat_dec_eq(v_k_357_, v_k_361_);
if (v___x_369_ == 0)
{
lean_object* v_impl_370_; lean_object* v___x_371_; 
lean_del_object(v___x_366_);
lean_dec(v_size_360_);
v_impl_370_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_b_u2082_356_, v_k_357_, v_r_364_);
v___x_371_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_361_, v_v_362_, v_l_363_, v_impl_370_);
return v___x_371_;
}
else
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v_val_374_; lean_object* v___x_376_; 
lean_dec(v_k_361_);
v___x_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_372_, 0, v_v_362_);
v___x_373_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(v_b_u2082_356_, v___f_359_, v___x_372_);
v_val_374_ = lean_ctor_get(v___x_373_, 0);
lean_inc(v_val_374_);
lean_dec(v___x_373_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 2, v_val_374_);
lean_ctor_set(v___x_366_, 1, v_k_357_);
v___x_376_ = v___x_366_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_size_360_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v_k_357_);
lean_ctor_set(v_reuseFailAlloc_377_, 2, v_val_374_);
lean_ctor_set(v_reuseFailAlloc_377_, 3, v_l_363_);
lean_ctor_set(v_reuseFailAlloc_377_, 4, v_r_364_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
return v___x_376_;
}
}
}
else
{
lean_object* v_impl_378_; lean_object* v___x_379_; 
lean_del_object(v___x_366_);
lean_dec(v_size_360_);
v_impl_378_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_b_u2082_356_, v_k_357_, v_l_363_);
v___x_379_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_361_, v_v_362_, v_impl_378_, v_r_364_);
return v___x_379_;
}
}
}
else
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v_val_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_381_ = lean_box(0);
v___x_382_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(v_b_u2082_356_, v___f_359_, v___x_381_);
v_val_383_ = lean_ctor_get(v___x_382_, 0);
lean_inc(v_val_383_);
lean_dec(v___x_382_);
v___x_384_ = lean_unsigned_to_nat(1u);
v___x_385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v_k_357_);
lean_ctor_set(v___x_385_, 2, v_val_383_);
lean_ctor_set(v___x_385_, 3, v_t_358_);
lean_ctor_set(v___x_385_, 4, v_t_358_);
return v___x_385_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(lean_object* v_init_386_, lean_object* v_x_387_){
_start:
{
if (!lean_is_scalar(v_x_387_))
{
lean_object* v_k_388_; lean_object* v_v_389_; lean_object* v_l_390_; lean_object* v_r_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_k_388_ = lean_ctor_get(v_x_387_, 1);
lean_inc(v_k_388_);
v_v_389_ = lean_ctor_get(v_x_387_, 2);
lean_inc(v_v_389_);
v_l_390_ = lean_ctor_get(v_x_387_, 3);
lean_inc(v_l_390_);
v_r_391_ = lean_ctor_get(v_x_387_, 4);
lean_inc(v_r_391_);
lean_dec_ref_known(v_x_387_, 5);
v___x_392_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(v_init_386_, v_l_390_);
v___x_393_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_v_389_, v_k_388_, v___x_392_);
v_init_386_ = v___x_393_;
v_x_387_ = v_r_391_;
goto _start;
}
else
{
return v_init_386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge(lean_object* v_t_u2081_395_, lean_object* v_t_u2082_396_){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(v_t_u2081_395_, v_t_u2082_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0(lean_object* v_b_u2082_398_, lean_object* v_k_399_, lean_object* v_t_400_, lean_object* v_hl_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_b_u2082_398_, v_k_399_, v_t_400_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1(lean_object* v_init_403_, lean_object* v_t_404_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(v_init_403_, v_t_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg___lam__0(lean_object* v_toPure_406_, lean_object* v_____do__lift_407_){
_start:
{
lean_object* v_expr_408_; lean_object* v___x_409_; 
v_expr_408_ = lean_ctor_get(v_____do__lift_407_, 0);
lean_inc_ref(v_expr_408_);
lean_dec_ref(v_____do__lift_407_);
v___x_409_ = lean_apply_2(v_toPure_406_, lean_box(0), v_expr_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(lean_object* v_inst_410_, lean_object* v_inst_411_){
_start:
{
lean_object* v_toApplicative_412_; lean_object* v_toBind_413_; lean_object* v_toPure_414_; lean_object* v___f_415_; lean_object* v___x_416_; 
v_toApplicative_412_ = lean_ctor_get(v_inst_410_, 0);
lean_inc_ref(v_toApplicative_412_);
v_toBind_413_ = lean_ctor_get(v_inst_410_, 1);
lean_inc(v_toBind_413_);
lean_dec_ref(v_inst_410_);
v_toPure_414_ = lean_ctor_get(v_toApplicative_412_, 1);
lean_inc(v_toPure_414_);
lean_dec_ref(v_toApplicative_412_);
v___f_415_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg___lam__0), 2, 1);
lean_closure_set(v___f_415_, 0, v_toPure_414_);
v___x_416_ = lean_apply_4(v_toBind_413_, lean_box(0), lean_box(0), v_inst_411_, v___f_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr(lean_object* v_m_417_, lean_object* v_inst_418_, lean_object* v_inst_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_418_, v_inst_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg___lam__0(lean_object* v_toPure_421_, lean_object* v_____do__lift_422_){
_start:
{
lean_object* v_pos_423_; lean_object* v___x_424_; 
v_pos_423_ = lean_ctor_get(v_____do__lift_422_, 1);
lean_inc(v_pos_423_);
lean_dec_ref(v_____do__lift_422_);
v___x_424_ = lean_apply_2(v_toPure_421_, lean_box(0), v_pos_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(lean_object* v_inst_425_, lean_object* v_inst_426_){
_start:
{
lean_object* v_toApplicative_427_; lean_object* v_toBind_428_; lean_object* v_toPure_429_; lean_object* v___f_430_; lean_object* v___x_431_; 
v_toApplicative_427_ = lean_ctor_get(v_inst_425_, 0);
lean_inc_ref(v_toApplicative_427_);
v_toBind_428_ = lean_ctor_get(v_inst_425_, 1);
lean_inc(v_toBind_428_);
lean_dec_ref(v_inst_425_);
v_toPure_429_ = lean_ctor_get(v_toApplicative_427_, 1);
lean_inc(v_toPure_429_);
lean_dec_ref(v_toApplicative_427_);
v___f_430_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg___lam__0), 2, 1);
lean_closure_set(v___f_430_, 0, v_toPure_429_);
v___x_431_ = lean_apply_4(v_toBind_428_, lean_box(0), lean_box(0), v_inst_426_, v___f_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos(lean_object* v_m_432_, lean_object* v_inst_433_, lean_object* v_inst_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_433_, v_inst_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0(lean_object* v_childIdx_436_, lean_object* v_child_437_, lean_object* v_cfg_438_){
_start:
{
lean_object* v_pos_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_447_; 
v_pos_439_ = lean_ctor_get(v_cfg_438_, 1);
v_isSharedCheck_447_ = !lean_is_exclusive(v_cfg_438_);
if (v_isSharedCheck_447_ == 0)
{
lean_object* v_unused_448_; 
v_unused_448_ = lean_ctor_get(v_cfg_438_, 0);
lean_dec(v_unused_448_);
v___x_441_ = v_cfg_438_;
v_isShared_442_ = v_isSharedCheck_447_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_pos_439_);
lean_dec(v_cfg_438_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_447_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_443_ = l_Lean_SubExpr_Pos_push(v_pos_439_, v_childIdx_436_);
lean_dec(v_pos_439_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 1, v___x_443_);
lean_ctor_set(v___x_441_, 0, v_child_437_);
v___x_445_ = v___x_441_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v_child_437_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v___x_443_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0___boxed(lean_object* v_childIdx_449_, lean_object* v_child_450_, lean_object* v_cfg_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0(v_childIdx_449_, v_child_450_, v_cfg_451_);
lean_dec(v_childIdx_449_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(lean_object* v_inst_453_, lean_object* v_child_454_, lean_object* v_childIdx_455_, lean_object* v_x_456_){
_start:
{
lean_object* v___f_457_; lean_object* v___x_458_; 
v___f_457_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_457_, 0, v_childIdx_455_);
lean_closure_set(v___f_457_, 1, v_child_454_);
v___x_458_ = lean_apply_3(v_inst_453_, lean_box(0), v___f_457_, v_x_456_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend(lean_object* v_00_u03b1_459_, lean_object* v_m_460_, lean_object* v_inst_461_, lean_object* v_child_462_, lean_object* v_childIdx_463_, lean_object* v_x_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_461_, v_child_462_, v_childIdx_463_, v_x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0(lean_object* v_inst_466_, lean_object* v_x_467_, lean_object* v_____do__lift_468_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_469_ = l_Lean_Expr_appFn_x21(v_____do__lift_468_);
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_466_, v___x_469_, v___x_470_, v_x_467_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0___boxed(lean_object* v_inst_472_, lean_object* v_x_473_, lean_object* v_____do__lift_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0(v_inst_472_, v_x_473_, v_____do__lift_474_);
lean_dec_ref(v_____do__lift_474_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(lean_object* v_inst_476_, lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_x_479_){
_start:
{
lean_object* v_toBind_480_; lean_object* v___f_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
v_toBind_480_ = lean_ctor_get(v_inst_476_, 1);
lean_inc(v_toBind_480_);
v___f_481_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_481_, 0, v_inst_478_);
lean_closure_set(v___f_481_, 1, v_x_479_);
v___x_482_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_476_, v_inst_477_);
v___x_483_ = lean_apply_4(v_toBind_480_, lean_box(0), lean_box(0), v___x_482_, v___f_481_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn(lean_object* v_00_u03b1_484_, lean_object* v_m_485_, lean_object* v_inst_486_, lean_object* v_inst_487_, lean_object* v_inst_488_, lean_object* v_x_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(v_inst_486_, v_inst_487_, v_inst_488_, v_x_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0(lean_object* v_inst_491_, lean_object* v_x_492_, lean_object* v_____do__lift_493_){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_494_ = l_Lean_Expr_appArg_x21(v_____do__lift_493_);
v___x_495_ = lean_unsigned_to_nat(1u);
v___x_496_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_491_, v___x_494_, v___x_495_, v_x_492_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0___boxed(lean_object* v_inst_497_, lean_object* v_x_498_, lean_object* v_____do__lift_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0(v_inst_497_, v_x_498_, v_____do__lift_499_);
lean_dec_ref(v_____do__lift_499_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(lean_object* v_inst_501_, lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_x_504_){
_start:
{
lean_object* v_toBind_505_; lean_object* v___f_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v_toBind_505_ = lean_ctor_get(v_inst_501_, 1);
lean_inc(v_toBind_505_);
v___f_506_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_506_, 0, v_inst_503_);
lean_closure_set(v___f_506_, 1, v_x_504_);
v___x_507_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_501_, v_inst_502_);
v___x_508_ = lean_apply_4(v_toBind_505_, lean_box(0), lean_box(0), v___x_507_, v___f_506_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg(lean_object* v_00_u03b1_509_, lean_object* v_m_510_, lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_inst_513_, lean_object* v_x_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(v_inst_511_, v_inst_512_, v_inst_513_, v_x_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__0(lean_object* v_inst_516_, lean_object* v_x_517_, lean_object* v_____do__lift_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = l_Lean_SubExpr_Pos_typeCoord;
v___x_520_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_516_, v_____do__lift_518_, v___x_519_, v_x_517_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__1(lean_object* v_inst_521_, lean_object* v_toBind_522_, lean_object* v___f_523_, lean_object* v_____do__lift_524_){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_525_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_525_, 0, v_____do__lift_524_);
v___x_526_ = lean_apply_2(v_inst_521_, lean_box(0), v___x_525_);
v___x_527_ = lean_apply_4(v_toBind_522_, lean_box(0), lean_box(0), v___x_526_, v___f_523_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg(lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_x_532_){
_start:
{
lean_object* v_toBind_533_; lean_object* v___f_534_; lean_object* v___f_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v_toBind_533_ = lean_ctor_get(v_inst_528_, 1);
lean_inc_n(v_toBind_533_, 2);
v___f_534_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__0), 3, 2);
lean_closure_set(v___f_534_, 0, v_inst_530_);
lean_closure_set(v___f_534_, 1, v_x_532_);
v___f_535_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__1), 4, 3);
lean_closure_set(v___f_535_, 0, v_inst_531_);
lean_closure_set(v___f_535_, 1, v_toBind_533_);
lean_closure_set(v___f_535_, 2, v___f_534_);
v___x_536_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_528_, v_inst_529_);
v___x_537_ = lean_apply_4(v_toBind_533_, lean_box(0), lean_box(0), v___x_536_, v___f_535_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType(lean_object* v_00_u03b1_538_, lean_object* v_m_539_, lean_object* v_inst_540_, lean_object* v_inst_541_, lean_object* v_inst_542_, lean_object* v_inst_543_, lean_object* v_x_544_){
_start:
{
lean_object* v___x_545_; 
v___x_545_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg(v_inst_540_, v_inst_541_, v_inst_542_, v_inst_543_, v_x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__0(lean_object* v_xa_546_, lean_object* v_inst_547_, lean_object* v_inst_548_, lean_object* v_inst_549_, lean_object* v_acc_550_){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_apply_1(v_xa_546_, v_acc_550_);
v___x_552_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(v_inst_547_, v_inst_548_, v_inst_549_, v___x_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1(lean_object* v_xf_553_, lean_object* v_inst_554_, lean_object* v_inst_555_, lean_object* v_inst_556_, lean_object* v_xa_557_, lean_object* v_toBind_558_, lean_object* v___f_559_, lean_object* v_____do__lift_560_){
_start:
{
uint8_t v___x_561_; 
v___x_561_ = l_Lean_Expr_isApp(v_____do__lift_560_);
if (v___x_561_ == 0)
{
lean_dec(v___f_559_);
lean_dec(v_toBind_558_);
lean_dec(v_xa_557_);
lean_dec(v_inst_556_);
lean_dec(v_inst_555_);
lean_dec_ref(v_inst_554_);
return v_xf_553_;
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
lean_inc(v_inst_556_);
lean_inc(v_inst_555_);
lean_inc_ref(v_inst_554_);
v___x_562_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(v_inst_554_, v_inst_555_, v_inst_556_, v_xf_553_, v_xa_557_);
v___x_563_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(v_inst_554_, v_inst_555_, v_inst_556_, v___x_562_);
v___x_564_ = lean_apply_4(v_toBind_558_, lean_box(0), lean_box(0), v___x_563_, v___f_559_);
return v___x_564_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1___boxed(lean_object* v_xf_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_inst_568_, lean_object* v_xa_569_, lean_object* v_toBind_570_, lean_object* v___f_571_, lean_object* v_____do__lift_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1(v_xf_565_, v_inst_566_, v_inst_567_, v_inst_568_, v_xa_569_, v_toBind_570_, v___f_571_, v_____do__lift_572_);
lean_dec_ref(v_____do__lift_572_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(lean_object* v_inst_574_, lean_object* v_inst_575_, lean_object* v_inst_576_, lean_object* v_xf_577_, lean_object* v_xa_578_){
_start:
{
lean_object* v_toBind_579_; lean_object* v___f_580_; lean_object* v___f_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v_toBind_579_ = lean_ctor_get(v_inst_574_, 1);
lean_inc_n(v_toBind_579_, 2);
lean_inc(v_inst_576_);
lean_inc_n(v_inst_575_, 2);
lean_inc_ref_n(v_inst_574_, 2);
lean_inc(v_xa_578_);
v___f_580_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__0), 5, 4);
lean_closure_set(v___f_580_, 0, v_xa_578_);
lean_closure_set(v___f_580_, 1, v_inst_574_);
lean_closure_set(v___f_580_, 2, v_inst_575_);
lean_closure_set(v___f_580_, 3, v_inst_576_);
v___f_581_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_581_, 0, v_xf_577_);
lean_closure_set(v___f_581_, 1, v_inst_574_);
lean_closure_set(v___f_581_, 2, v_inst_575_);
lean_closure_set(v___f_581_, 3, v_inst_576_);
lean_closure_set(v___f_581_, 4, v_xa_578_);
lean_closure_set(v___f_581_, 5, v_toBind_579_);
lean_closure_set(v___f_581_, 6, v___f_580_);
v___x_582_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_574_, v_inst_575_);
v___x_583_ = lean_apply_4(v_toBind_579_, lean_box(0), lean_box(0), v___x_582_, v___f_581_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs(lean_object* v_00_u03b1_584_, lean_object* v_m_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_inst_588_, lean_object* v_xf_589_, lean_object* v_xa_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(v_inst_586_, v_inst_587_, v_inst_588_, v_xf_589_, v_xa_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__0(lean_object* v_xa_592_, lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_inst_595_, lean_object* v_acc_596_){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_apply_1(v_xa_592_, v_acc_596_);
v___x_598_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(v_inst_593_, v_inst_594_, v_inst_595_, v___x_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1(lean_object* v_maxArgs_599_, lean_object* v_inst_600_, lean_object* v_inst_601_, lean_object* v_inst_602_, lean_object* v_xf_603_, lean_object* v_xa_604_, lean_object* v_toBind_605_, lean_object* v___f_606_, lean_object* v_____do__lift_607_){
_start:
{
lean_object* v_zero_608_; uint8_t v_isZero_609_; 
v_zero_608_ = lean_unsigned_to_nat(0u);
v_isZero_609_ = lean_nat_dec_eq(v_maxArgs_599_, v_zero_608_);
if (v_isZero_609_ == 0)
{
if (lean_ptr_tag(v_____do__lift_607_) == 5)
{
lean_object* v_one_610_; lean_object* v_n_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v_one_610_ = lean_unsigned_to_nat(1u);
v_n_611_ = lean_nat_sub(v_maxArgs_599_, v_one_610_);
lean_inc(v_inst_602_);
lean_inc(v_inst_601_);
lean_inc_ref(v_inst_600_);
v___x_612_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(v_inst_600_, v_inst_601_, v_inst_602_, v_n_611_, v_xf_603_, v_xa_604_);
v___x_613_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(v_inst_600_, v_inst_601_, v_inst_602_, v___x_612_);
v___x_614_ = lean_apply_4(v_toBind_605_, lean_box(0), lean_box(0), v___x_613_, v___f_606_);
return v___x_614_;
}
else
{
lean_dec(v___f_606_);
lean_dec(v_toBind_605_);
lean_dec(v_xa_604_);
lean_dec(v_inst_602_);
lean_dec(v_inst_601_);
lean_dec_ref(v_inst_600_);
return v_xf_603_;
}
}
else
{
lean_dec(v___f_606_);
lean_dec(v_toBind_605_);
lean_dec(v_xa_604_);
lean_dec(v_inst_602_);
lean_dec(v_inst_601_);
lean_dec_ref(v_inst_600_);
return v_xf_603_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1___boxed(lean_object* v_maxArgs_615_, lean_object* v_inst_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_xf_619_, lean_object* v_xa_620_, lean_object* v_toBind_621_, lean_object* v___f_622_, lean_object* v_____do__lift_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1(v_maxArgs_615_, v_inst_616_, v_inst_617_, v_inst_618_, v_xf_619_, v_xa_620_, v_toBind_621_, v___f_622_, v_____do__lift_623_);
lean_dec_ref(v_____do__lift_623_);
lean_dec(v_maxArgs_615_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(lean_object* v_inst_625_, lean_object* v_inst_626_, lean_object* v_inst_627_, lean_object* v_maxArgs_628_, lean_object* v_xf_629_, lean_object* v_xa_630_){
_start:
{
lean_object* v_toBind_631_; lean_object* v___f_632_; lean_object* v___f_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_toBind_631_ = lean_ctor_get(v_inst_625_, 1);
lean_inc_n(v_toBind_631_, 2);
lean_inc(v_inst_627_);
lean_inc_n(v_inst_626_, 2);
lean_inc_ref_n(v_inst_625_, 2);
lean_inc(v_xa_630_);
v___f_632_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__0), 5, 4);
lean_closure_set(v___f_632_, 0, v_xa_630_);
lean_closure_set(v___f_632_, 1, v_inst_625_);
lean_closure_set(v___f_632_, 2, v_inst_626_);
lean_closure_set(v___f_632_, 3, v_inst_627_);
v___f_633_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_633_, 0, v_maxArgs_628_);
lean_closure_set(v___f_633_, 1, v_inst_625_);
lean_closure_set(v___f_633_, 2, v_inst_626_);
lean_closure_set(v___f_633_, 3, v_inst_627_);
lean_closure_set(v___f_633_, 4, v_xf_629_);
lean_closure_set(v___f_633_, 5, v_xa_630_);
lean_closure_set(v___f_633_, 6, v_toBind_631_);
lean_closure_set(v___f_633_, 7, v___f_632_);
v___x_634_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_625_, v_inst_626_);
v___x_635_ = lean_apply_4(v_toBind_631_, lean_box(0), lean_box(0), v___x_634_, v___f_633_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs(lean_object* v_00_u03b1_636_, lean_object* v_m_637_, lean_object* v_inst_638_, lean_object* v_inst_639_, lean_object* v_inst_640_, lean_object* v_maxArgs_641_, lean_object* v_xf_642_, lean_object* v_xa_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(v_inst_638_, v_inst_639_, v_inst_640_, v_maxArgs_641_, v_xf_642_, v_xa_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0(lean_object* v___y_645_, lean_object* v_e_646_, lean_object* v_newPos_647_, lean_object* v_cfg_648_){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = l_Lean_Expr_getBoundedAppFn(v___y_645_, v_e_646_);
v___x_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set(v___x_650_, 1, v_newPos_647_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0___boxed(lean_object* v___y_651_, lean_object* v_e_652_, lean_object* v_newPos_653_, lean_object* v_cfg_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0(v___y_651_, v_e_652_, v_newPos_653_, v_cfg_654_);
lean_dec_ref(v_cfg_654_);
lean_dec_ref(v_e_652_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1(lean_object* v___y_656_, lean_object* v_e_657_, lean_object* v_inst_658_, lean_object* v_xf_659_, lean_object* v_____do__lift_660_){
_start:
{
lean_object* v_newPos_661_; lean_object* v___f_662_; lean_object* v___x_663_; 
v_newPos_661_ = l_Lean_SubExpr_Pos_pushNaryFn(v___y_656_, v_____do__lift_660_);
v___f_662_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_662_, 0, v___y_656_);
lean_closure_set(v___f_662_, 1, v_e_657_);
lean_closure_set(v___f_662_, 2, v_newPos_661_);
v___x_663_ = lean_apply_3(v_inst_658_, lean_box(0), v___f_662_, v_xf_659_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1___boxed(lean_object* v___y_664_, lean_object* v_e_665_, lean_object* v_inst_666_, lean_object* v_xf_667_, lean_object* v_____do__lift_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1(v___y_664_, v_e_665_, v_inst_666_, v_xf_667_, v_____do__lift_668_);
lean_dec(v_____do__lift_668_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__2(lean_object* v_inst_670_, lean_object* v_xf_671_, lean_object* v_inst_672_, lean_object* v_inst_673_, lean_object* v_toBind_674_, lean_object* v_maxArgs_675_, lean_object* v_e_676_){
_start:
{
lean_object* v___y_678_; lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_682_ = l_Lean_Expr_getAppNumArgs(v_e_676_);
v___x_683_ = lean_nat_dec_le(v_maxArgs_675_, v___x_682_);
if (v___x_683_ == 0)
{
lean_dec(v_maxArgs_675_);
v___y_678_ = v___x_682_;
goto v___jp_677_;
}
else
{
lean_dec(v___x_682_);
v___y_678_ = v_maxArgs_675_;
goto v___jp_677_;
}
v___jp_677_:
{
lean_object* v___f_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___f_679_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_679_, 0, v___y_678_);
lean_closure_set(v___f_679_, 1, v_e_676_);
lean_closure_set(v___f_679_, 2, v_inst_670_);
lean_closure_set(v___f_679_, 3, v_xf_671_);
v___x_680_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_672_, v_inst_673_);
v___x_681_ = lean_apply_4(v_toBind_674_, lean_box(0), lean_box(0), v___x_680_, v___f_679_);
return v___x_681_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg(lean_object* v_inst_684_, lean_object* v_inst_685_, lean_object* v_inst_686_, lean_object* v_maxArgs_687_, lean_object* v_xf_688_){
_start:
{
lean_object* v_toBind_689_; lean_object* v___f_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v_toBind_689_ = lean_ctor_get(v_inst_684_, 1);
lean_inc_n(v_toBind_689_, 2);
lean_inc(v_inst_685_);
lean_inc_ref(v_inst_684_);
v___f_690_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__2), 7, 6);
lean_closure_set(v___f_690_, 0, v_inst_686_);
lean_closure_set(v___f_690_, 1, v_xf_688_);
lean_closure_set(v___f_690_, 2, v_inst_684_);
lean_closure_set(v___f_690_, 3, v_inst_685_);
lean_closure_set(v___f_690_, 4, v_toBind_689_);
lean_closure_set(v___f_690_, 5, v_maxArgs_687_);
v___x_691_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_684_, v_inst_685_);
v___x_692_ = lean_apply_4(v_toBind_689_, lean_box(0), lean_box(0), v___x_691_, v___f_690_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn(lean_object* v_00_u03b1_693_, lean_object* v_m_694_, lean_object* v_inst_695_, lean_object* v_inst_696_, lean_object* v_inst_697_, lean_object* v_maxArgs_698_, lean_object* v_xf_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg(v_inst_695_, v_inst_696_, v_inst_697_, v_maxArgs_698_, v_xf_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0(lean_object* v_inst_701_, lean_object* v_x_702_, lean_object* v_____do__lift_703_){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_704_ = l_Lean_Expr_bindingDomain_x21(v_____do__lift_703_);
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_701_, v___x_704_, v___x_705_, v_x_702_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0___boxed(lean_object* v_inst_707_, lean_object* v_x_708_, lean_object* v_____do__lift_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0(v_inst_707_, v_x_708_, v_____do__lift_709_);
lean_dec_ref(v_____do__lift_709_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg(lean_object* v_inst_711_, lean_object* v_inst_712_, lean_object* v_inst_713_, lean_object* v_x_714_){
_start:
{
lean_object* v_toBind_715_; lean_object* v___f_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v_toBind_715_ = lean_ctor_get(v_inst_711_, 1);
lean_inc(v_toBind_715_);
v___f_716_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_716_, 0, v_inst_713_);
lean_closure_set(v___f_716_, 1, v_x_714_);
v___x_717_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_711_, v_inst_712_);
v___x_718_ = lean_apply_4(v_toBind_715_, lean_box(0), lean_box(0), v___x_717_, v___f_716_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain(lean_object* v_00_u03b1_719_, lean_object* v_m_720_, lean_object* v_inst_721_, lean_object* v_inst_722_, lean_object* v_inst_723_, lean_object* v_x_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg(v_inst_721_, v_inst_722_, v_inst_723_, v_x_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0(lean_object* v_e_726_, lean_object* v_fvar_727_, lean_object* v_x_728_, lean_object* v_inst_729_, lean_object* v_b_730_){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_731_ = l_Lean_Expr_bindingBody_x21(v_e_726_);
v___x_732_ = lean_expr_instantiate1(v___x_731_, v_fvar_727_);
lean_dec_ref(v___x_731_);
v___x_733_ = lean_unsigned_to_nat(1u);
v___x_734_ = lean_apply_1(v_x_728_, v_b_730_);
v___x_735_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_729_, v___x_732_, v___x_733_, v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0___boxed(lean_object* v_e_736_, lean_object* v_fvar_737_, lean_object* v_x_738_, lean_object* v_inst_739_, lean_object* v_b_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0(v_e_736_, v_fvar_737_, v_x_738_, v_inst_739_, v_b_740_);
lean_dec_ref(v_fvar_737_);
lean_dec_ref(v_e_736_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__1(lean_object* v_e_742_, lean_object* v_x_743_, lean_object* v_inst_744_, lean_object* v_v_745_, lean_object* v_toBind_746_, lean_object* v_fvar_747_){
_start:
{
lean_object* v___f_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
lean_inc_ref(v_fvar_747_);
v___f_748_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_748_, 0, v_e_742_);
lean_closure_set(v___f_748_, 1, v_fvar_747_);
lean_closure_set(v___f_748_, 2, v_x_743_);
lean_closure_set(v___f_748_, 3, v_inst_744_);
v___x_749_ = lean_apply_1(v_v_745_, v_fvar_747_);
v___x_750_ = lean_apply_4(v_toBind_746_, lean_box(0), lean_box(0), v___x_749_, v___f_748_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__2(lean_object* v_x_751_, lean_object* v_inst_752_, lean_object* v_v_753_, lean_object* v_toBind_754_, lean_object* v_inst_755_, lean_object* v_inst_756_, lean_object* v_n_757_, lean_object* v_e_758_){
_start:
{
lean_object* v___f_759_; uint8_t v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; lean_object* v___x_763_; 
lean_inc_ref(v_e_758_);
v___f_759_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__1), 6, 5);
lean_closure_set(v___f_759_, 0, v_e_758_);
lean_closure_set(v___f_759_, 1, v_x_751_);
lean_closure_set(v___f_759_, 2, v_inst_752_);
lean_closure_set(v___f_759_, 3, v_v_753_);
lean_closure_set(v___f_759_, 4, v_toBind_754_);
v___x_760_ = l_Lean_Expr_binderInfo(v_e_758_);
v___x_761_ = l_Lean_Expr_bindingDomain_x21(v_e_758_);
lean_dec_ref(v_e_758_);
v___x_762_ = 0;
v___x_763_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_755_, v_inst_756_, v_n_757_, v___x_760_, v___x_761_, v___f_759_, v___x_762_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(lean_object* v_inst_764_, lean_object* v_inst_765_, lean_object* v_inst_766_, lean_object* v_inst_767_, lean_object* v_n_768_, lean_object* v_v_769_, lean_object* v_x_770_){
_start:
{
lean_object* v_toBind_771_; lean_object* v___f_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v_toBind_771_ = lean_ctor_get(v_inst_764_, 1);
lean_inc_n(v_toBind_771_, 2);
lean_inc_ref(v_inst_764_);
v___f_772_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__2), 8, 7);
lean_closure_set(v___f_772_, 0, v_x_770_);
lean_closure_set(v___f_772_, 1, v_inst_766_);
lean_closure_set(v___f_772_, 2, v_v_769_);
lean_closure_set(v___f_772_, 3, v_toBind_771_);
lean_closure_set(v___f_772_, 4, v_inst_767_);
lean_closure_set(v___f_772_, 5, v_inst_764_);
lean_closure_set(v___f_772_, 6, v_n_768_);
v___x_773_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_764_, v_inst_765_);
v___x_774_ = lean_apply_4(v_toBind_771_, lean_box(0), lean_box(0), v___x_773_, v___f_772_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27(lean_object* v_00_u03b1_775_, lean_object* v_m_776_, lean_object* v_inst_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_00_u03b2_781_, lean_object* v_n_782_, lean_object* v_v_783_, lean_object* v_x_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(v_inst_777_, v_inst_778_, v_inst_779_, v_inst_780_, v_n_782_, v_v_783_, v_x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0(lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
lean_inc(v_x_786_);
return v_x_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0___boxed(lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0(v_x_788_, v_x_789_);
lean_dec(v_x_788_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1(lean_object* v_toPure_791_, lean_object* v_x_792_){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = lean_box(0);
v___x_794_ = lean_apply_2(v_toPure_791_, lean_box(0), v___x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1___boxed(lean_object* v_toPure_795_, lean_object* v_x_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1(v_toPure_795_, v_x_796_);
lean_dec_ref(v_x_796_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg(lean_object* v_inst_798_, lean_object* v_inst_799_, lean_object* v_inst_800_, lean_object* v_inst_801_, lean_object* v_n_802_, lean_object* v_x_803_){
_start:
{
lean_object* v_toApplicative_804_; lean_object* v_toPure_805_; lean_object* v___f_806_; lean_object* v___f_807_; lean_object* v___x_808_; 
v_toApplicative_804_ = lean_ctor_get(v_inst_798_, 0);
v_toPure_805_ = lean_ctor_get(v_toApplicative_804_, 1);
v___f_806_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_806_, 0, v_x_803_);
lean_inc(v_toPure_805_);
v___f_807_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_807_, 0, v_toPure_805_);
v___x_808_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(v_inst_798_, v_inst_799_, v_inst_800_, v_inst_801_, v_n_802_, v___f_807_, v___f_806_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody(lean_object* v_00_u03b1_809_, lean_object* v_m_810_, lean_object* v_inst_811_, lean_object* v_inst_812_, lean_object* v_inst_813_, lean_object* v_inst_814_, lean_object* v_n_815_, lean_object* v_x_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg(v_inst_811_, v_inst_812_, v_inst_813_, v_inst_814_, v_n_815_, v_x_816_);
return v___x_817_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_821_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_822_ = lean_unsigned_to_nat(34u);
v___x_823_ = lean_unsigned_to_nat(110u);
v___x_824_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__1));
v___x_825_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_826_ = l_mkPanicMessageWithDecl(v___x_825_, v___x_824_, v___x_823_, v___x_822_, v___x_821_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0(lean_object* v_inst_827_, lean_object* v_x_828_, lean_object* v___x_829_, lean_object* v_____x_830_){
_start:
{
if (lean_ptr_tag(v_____x_830_) == 11)
{
lean_object* v_struct_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v_struct_831_ = lean_ctor_get(v_____x_830_, 2);
lean_inc_ref(v_struct_831_);
lean_dec_ref_known(v_____x_830_, 3);
v___x_832_ = lean_unsigned_to_nat(0u);
v___x_833_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_827_, v_struct_831_, v___x_832_, v_x_828_);
return v___x_833_;
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; 
lean_dec_ref(v_____x_830_);
lean_dec(v_x_828_);
lean_dec(v_inst_827_);
v___x_834_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3);
v___x_835_ = l_panic___redArg(v___x_829_, v___x_834_);
return v___x_835_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___boxed(lean_object* v_inst_836_, lean_object* v_x_837_, lean_object* v___x_838_, lean_object* v_____x_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0(v_inst_836_, v_x_837_, v___x_838_, v_____x_839_);
lean_dec(v___x_838_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg(lean_object* v_inst_841_, lean_object* v_inst_842_, lean_object* v_inst_843_, lean_object* v_inst_844_, lean_object* v_x_845_){
_start:
{
lean_object* v_toBind_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___f_849_; lean_object* v___x_850_; 
v_toBind_846_ = lean_ctor_get(v_inst_842_, 1);
lean_inc(v_toBind_846_);
lean_inc_ref(v_inst_842_);
v___x_847_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_842_, v_inst_843_);
v___x_848_ = l_instInhabitedOfMonad___redArg(v_inst_842_, v_inst_841_);
v___f_849_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_849_, 0, v_inst_844_);
lean_closure_set(v___f_849_, 1, v_x_845_);
lean_closure_set(v___f_849_, 2, v___x_848_);
v___x_850_ = lean_apply_4(v_toBind_846_, lean_box(0), lean_box(0), v___x_847_, v___f_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj(lean_object* v_00_u03b1_851_, lean_object* v_inst_852_, lean_object* v_m_853_, lean_object* v_inst_854_, lean_object* v_inst_855_, lean_object* v_inst_856_, lean_object* v_x_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg(v_inst_852_, v_inst_854_, v_inst_855_, v_inst_856_, v_x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__0(lean_object* v_expr_859_, lean_object* v_ctx_860_){
_start:
{
lean_object* v_pos_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_868_; 
v_pos_861_ = lean_ctor_get(v_ctx_860_, 1);
v_isSharedCheck_868_ = !lean_is_exclusive(v_ctx_860_);
if (v_isSharedCheck_868_ == 0)
{
lean_object* v_unused_869_; 
v_unused_869_ = lean_ctor_get(v_ctx_860_, 0);
lean_dec(v_unused_869_);
v___x_863_ = v_ctx_860_;
v_isShared_864_ = v_isSharedCheck_868_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_pos_861_);
lean_dec(v_ctx_860_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_868_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v___x_866_; 
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 0, v_expr_859_);
v___x_866_ = v___x_863_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_expr_859_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v_pos_861_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_871_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_872_ = lean_unsigned_to_nat(33u);
v___x_873_ = lean_unsigned_to_nat(114u);
v___x_874_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__0));
v___x_875_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_876_ = l_mkPanicMessageWithDecl(v___x_875_, v___x_874_, v___x_873_, v___x_872_, v___x_871_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1(lean_object* v_inst_877_, lean_object* v_x_878_, lean_object* v___x_879_, lean_object* v_____x_880_){
_start:
{
if (lean_ptr_tag(v_____x_880_) == 10)
{
lean_object* v_expr_881_; lean_object* v___f_882_; lean_object* v___x_883_; 
v_expr_881_ = lean_ctor_get(v_____x_880_, 1);
lean_inc_ref(v_expr_881_);
lean_dec_ref_known(v_____x_880_, 2);
v___f_882_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__0), 2, 1);
lean_closure_set(v___f_882_, 0, v_expr_881_);
v___x_883_ = lean_apply_3(v_inst_877_, lean_box(0), v___f_882_, v_x_878_);
return v___x_883_;
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; 
lean_dec_ref(v_____x_880_);
lean_dec(v_x_878_);
lean_dec(v_inst_877_);
v___x_884_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1);
v___x_885_ = l_panic___redArg(v___x_879_, v___x_884_);
return v___x_885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___boxed(lean_object* v_inst_886_, lean_object* v_x_887_, lean_object* v___x_888_, lean_object* v_____x_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1(v_inst_886_, v_x_887_, v___x_888_, v_____x_889_);
lean_dec(v___x_888_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg(lean_object* v_inst_891_, lean_object* v_inst_892_, lean_object* v_inst_893_, lean_object* v_inst_894_, lean_object* v_x_895_){
_start:
{
lean_object* v_toBind_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___f_899_; lean_object* v___x_900_; 
v_toBind_896_ = lean_ctor_get(v_inst_892_, 1);
lean_inc(v_toBind_896_);
lean_inc_ref(v_inst_892_);
v___x_897_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_892_, v_inst_893_);
v___x_898_ = l_instInhabitedOfMonad___redArg(v_inst_892_, v_inst_891_);
v___f_899_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_899_, 0, v_inst_894_);
lean_closure_set(v___f_899_, 1, v_x_895_);
lean_closure_set(v___f_899_, 2, v___x_898_);
v___x_900_ = lean_apply_4(v_toBind_896_, lean_box(0), lean_box(0), v___x_897_, v___f_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr(lean_object* v_00_u03b1_901_, lean_object* v_inst_902_, lean_object* v_m_903_, lean_object* v_inst_904_, lean_object* v_inst_905_, lean_object* v_inst_906_, lean_object* v_x_907_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg(v_inst_902_, v_inst_904_, v_inst_905_, v_inst_906_, v_x_907_);
return v___x_908_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_910_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_911_ = lean_unsigned_to_nat(38u);
v___x_912_ = lean_unsigned_to_nat(118u);
v___x_913_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__0));
v___x_914_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_915_ = l_mkPanicMessageWithDecl(v___x_914_, v___x_913_, v___x_912_, v___x_911_, v___x_910_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0(lean_object* v_inst_916_, lean_object* v_x_917_, lean_object* v___x_918_, lean_object* v_____x_919_){
_start:
{
if (lean_ptr_tag(v_____x_919_) == 8)
{
lean_object* v_type_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v_type_920_ = lean_ctor_get(v_____x_919_, 1);
lean_inc_ref(v_type_920_);
lean_dec_ref_known(v_____x_919_, 4);
v___x_921_ = lean_unsigned_to_nat(0u);
v___x_922_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_916_, v_type_920_, v___x_921_, v_x_917_);
return v___x_922_;
}
else
{
lean_object* v___x_923_; lean_object* v___x_924_; 
lean_dec_ref(v_____x_919_);
lean_dec(v_x_917_);
lean_dec(v_inst_916_);
v___x_923_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1);
v___x_924_ = l_panic___redArg(v___x_918_, v___x_923_);
return v___x_924_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___boxed(lean_object* v_inst_925_, lean_object* v_x_926_, lean_object* v___x_927_, lean_object* v_____x_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0(v_inst_925_, v_x_926_, v___x_927_, v_____x_928_);
lean_dec(v___x_927_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg(lean_object* v_inst_930_, lean_object* v_inst_931_, lean_object* v_inst_932_, lean_object* v_inst_933_, lean_object* v_x_934_){
_start:
{
lean_object* v_toBind_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___f_938_; lean_object* v___x_939_; 
v_toBind_935_ = lean_ctor_get(v_inst_931_, 1);
lean_inc(v_toBind_935_);
lean_inc_ref(v_inst_931_);
v___x_936_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_931_, v_inst_932_);
v___x_937_ = l_instInhabitedOfMonad___redArg(v_inst_931_, v_inst_930_);
v___f_938_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_938_, 0, v_inst_933_);
lean_closure_set(v___f_938_, 1, v_x_934_);
lean_closure_set(v___f_938_, 2, v___x_937_);
v___x_939_ = lean_apply_4(v_toBind_935_, lean_box(0), lean_box(0), v___x_936_, v___f_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType(lean_object* v_00_u03b1_940_, lean_object* v_inst_941_, lean_object* v_m_942_, lean_object* v_inst_943_, lean_object* v_inst_944_, lean_object* v_inst_945_, lean_object* v_x_946_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg(v_inst_941_, v_inst_943_, v_inst_944_, v_inst_945_, v_x_946_);
return v___x_947_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_949_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_950_ = lean_unsigned_to_nat(38u);
v___x_951_ = lean_unsigned_to_nat(122u);
v___x_952_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__0));
v___x_953_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_954_ = l_mkPanicMessageWithDecl(v___x_953_, v___x_952_, v___x_951_, v___x_950_, v___x_949_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0(lean_object* v_inst_955_, lean_object* v_x_956_, lean_object* v___x_957_, lean_object* v_____x_958_){
_start:
{
if (lean_ptr_tag(v_____x_958_) == 8)
{
lean_object* v_value_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v_value_959_ = lean_ctor_get(v_____x_958_, 2);
lean_inc_ref(v_value_959_);
lean_dec_ref_known(v_____x_958_, 4);
v___x_960_ = lean_unsigned_to_nat(1u);
v___x_961_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_955_, v_value_959_, v___x_960_, v_x_956_);
return v___x_961_;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; 
lean_dec_ref(v_____x_958_);
lean_dec(v_x_956_);
lean_dec(v_inst_955_);
v___x_962_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1);
v___x_963_ = l_panic___redArg(v___x_957_, v___x_962_);
return v___x_963_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___boxed(lean_object* v_inst_964_, lean_object* v_x_965_, lean_object* v___x_966_, lean_object* v_____x_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0(v_inst_964_, v_x_965_, v___x_966_, v_____x_967_);
lean_dec(v___x_966_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg(lean_object* v_inst_969_, lean_object* v_inst_970_, lean_object* v_inst_971_, lean_object* v_inst_972_, lean_object* v_x_973_){
_start:
{
lean_object* v_toBind_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___f_977_; lean_object* v___x_978_; 
v_toBind_974_ = lean_ctor_get(v_inst_970_, 1);
lean_inc(v_toBind_974_);
lean_inc_ref(v_inst_970_);
v___x_975_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_970_, v_inst_971_);
v___x_976_ = l_instInhabitedOfMonad___redArg(v_inst_970_, v_inst_969_);
v___f_977_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_977_, 0, v_inst_972_);
lean_closure_set(v___f_977_, 1, v_x_973_);
lean_closure_set(v___f_977_, 2, v___x_976_);
v___x_978_ = lean_apply_4(v_toBind_974_, lean_box(0), lean_box(0), v___x_975_, v___f_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue(lean_object* v_00_u03b1_979_, lean_object* v_inst_980_, lean_object* v_m_981_, lean_object* v_inst_982_, lean_object* v_inst_983_, lean_object* v_inst_984_, lean_object* v_x_985_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg(v_inst_980_, v_inst_982_, v_inst_983_, v_inst_984_, v_x_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0(lean_object* v_body_987_, lean_object* v_inst_988_, lean_object* v_x_989_, lean_object* v_fvar_990_){
_start:
{
lean_object* v_b_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v_b_991_ = lean_expr_instantiate1(v_body_987_, v_fvar_990_);
v___x_992_ = lean_unsigned_to_nat(2u);
v___x_993_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_988_, v_b_991_, v___x_992_, v_x_989_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0___boxed(lean_object* v_body_994_, lean_object* v_inst_995_, lean_object* v_x_996_, lean_object* v_fvar_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0(v_body_994_, v_inst_995_, v_x_996_, v_fvar_997_);
lean_dec_ref(v_fvar_997_);
lean_dec_ref(v_body_994_);
return v_res_998_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1000_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_1001_ = lean_unsigned_to_nat(43u);
v___x_1002_ = lean_unsigned_to_nat(126u);
v___x_1003_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__0));
v___x_1004_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_1005_ = l_mkPanicMessageWithDecl(v___x_1004_, v___x_1003_, v___x_1002_, v___x_1001_, v___x_1000_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1(lean_object* v_inst_1006_, lean_object* v_x_1007_, lean_object* v_inst_1008_, lean_object* v_inst_1009_, lean_object* v___x_1010_, lean_object* v_____x_1011_){
_start:
{
if (lean_ptr_tag(v_____x_1011_) == 8)
{
lean_object* v_declName_1012_; lean_object* v_type_1013_; lean_object* v_value_1014_; lean_object* v_body_1015_; uint8_t v_nondep_1016_; lean_object* v___f_1017_; uint8_t v___x_1018_; lean_object* v___x_1019_; 
v_declName_1012_ = lean_ctor_get(v_____x_1011_, 0);
lean_inc(v_declName_1012_);
v_type_1013_ = lean_ctor_get(v_____x_1011_, 1);
lean_inc_ref(v_type_1013_);
v_value_1014_ = lean_ctor_get(v_____x_1011_, 2);
lean_inc_ref(v_value_1014_);
v_body_1015_ = lean_ctor_get(v_____x_1011_, 3);
lean_inc_ref(v_body_1015_);
v_nondep_1016_ = lean_ctor_get_uint8(v_____x_1011_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_____x_1011_, 4);
v___f_1017_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1017_, 0, v_body_1015_);
lean_closure_set(v___f_1017_, 1, v_inst_1006_);
lean_closure_set(v___f_1017_, 2, v_x_1007_);
v___x_1018_ = 0;
v___x_1019_ = l_Lean_Meta_withLetDecl___redArg(v_inst_1008_, v_inst_1009_, v_declName_1012_, v_type_1013_, v_value_1014_, v___f_1017_, v_nondep_1016_, v___x_1018_);
return v___x_1019_;
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
lean_dec_ref(v_____x_1011_);
lean_dec_ref(v_inst_1009_);
lean_dec_ref(v_inst_1008_);
lean_dec(v_x_1007_);
lean_dec(v_inst_1006_);
v___x_1020_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1);
v___x_1021_ = l_panic___redArg(v___x_1010_, v___x_1020_);
return v___x_1021_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___boxed(lean_object* v_inst_1022_, lean_object* v_x_1023_, lean_object* v_inst_1024_, lean_object* v_inst_1025_, lean_object* v___x_1026_, lean_object* v_____x_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1(v_inst_1022_, v_x_1023_, v_inst_1024_, v_inst_1025_, v___x_1026_, v_____x_1027_);
lean_dec(v___x_1026_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg(lean_object* v_inst_1029_, lean_object* v_inst_1030_, lean_object* v_inst_1031_, lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_x_1034_){
_start:
{
lean_object* v_toBind_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___f_1038_; lean_object* v___x_1039_; 
v_toBind_1035_ = lean_ctor_get(v_inst_1030_, 1);
lean_inc(v_toBind_1035_);
lean_inc_ref_n(v_inst_1030_, 2);
v___x_1036_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_1030_, v_inst_1031_);
v___x_1037_ = l_instInhabitedOfMonad___redArg(v_inst_1030_, v_inst_1029_);
v___f_1038_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1038_, 0, v_inst_1032_);
lean_closure_set(v___f_1038_, 1, v_x_1034_);
lean_closure_set(v___f_1038_, 2, v_inst_1033_);
lean_closure_set(v___f_1038_, 3, v_inst_1030_);
lean_closure_set(v___f_1038_, 4, v___x_1037_);
v___x_1039_ = lean_apply_4(v_toBind_1035_, lean_box(0), lean_box(0), v___x_1036_, v___f_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody(lean_object* v_00_u03b1_1040_, lean_object* v_inst_1041_, lean_object* v_m_1042_, lean_object* v_inst_1043_, lean_object* v_inst_1044_, lean_object* v_inst_1045_, lean_object* v_inst_1046_, lean_object* v_x_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg(v_inst_1041_, v_inst_1043_, v_inst_1044_, v_inst_1045_, v_inst_1046_, v_x_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0(lean_object* v_e_1049_, lean_object* v_newPos_1050_, lean_object* v_cfg_1051_){
_start:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = l_Lean_Expr_getAppFn(v_e_1049_);
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
lean_ctor_set(v___x_1053_, 1, v_newPos_1050_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0___boxed(lean_object* v_e_1054_, lean_object* v_newPos_1055_, lean_object* v_cfg_1056_){
_start:
{
lean_object* v_res_1057_; 
v_res_1057_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0(v_e_1054_, v_newPos_1055_, v_cfg_1056_);
lean_dec_ref(v_cfg_1056_);
lean_dec_ref(v_e_1054_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1(lean_object* v_e_1058_, lean_object* v_inst_1059_, lean_object* v_x_1060_, lean_object* v_____do__lift_1061_){
_start:
{
lean_object* v___x_1062_; lean_object* v_newPos_1063_; lean_object* v___f_1064_; lean_object* v___x_1065_; 
v___x_1062_ = l_Lean_Expr_getAppNumArgs(v_e_1058_);
v_newPos_1063_ = l_Lean_SubExpr_Pos_pushNaryFn(v___x_1062_, v_____do__lift_1061_);
lean_dec(v___x_1062_);
v___f_1064_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1064_, 0, v_e_1058_);
lean_closure_set(v___f_1064_, 1, v_newPos_1063_);
v___x_1065_ = lean_apply_3(v_inst_1059_, lean_box(0), v___f_1064_, v_x_1060_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1___boxed(lean_object* v_e_1066_, lean_object* v_inst_1067_, lean_object* v_x_1068_, lean_object* v_____do__lift_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1(v_e_1066_, v_inst_1067_, v_x_1068_, v_____do__lift_1069_);
lean_dec(v_____do__lift_1069_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__2(lean_object* v_inst_1071_, lean_object* v_x_1072_, lean_object* v_inst_1073_, lean_object* v_inst_1074_, lean_object* v_toBind_1075_, lean_object* v_e_1076_){
_start:
{
lean_object* v___f_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___f_1077_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1077_, 0, v_e_1076_);
lean_closure_set(v___f_1077_, 1, v_inst_1071_);
lean_closure_set(v___f_1077_, 2, v_x_1072_);
v___x_1078_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_1073_, v_inst_1074_);
v___x_1079_ = lean_apply_4(v_toBind_1075_, lean_box(0), lean_box(0), v___x_1078_, v___f_1077_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg(lean_object* v_inst_1080_, lean_object* v_inst_1081_, lean_object* v_inst_1082_, lean_object* v_x_1083_){
_start:
{
lean_object* v_toBind_1084_; lean_object* v___f_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_toBind_1084_ = lean_ctor_get(v_inst_1080_, 1);
lean_inc_n(v_toBind_1084_, 2);
lean_inc(v_inst_1081_);
lean_inc_ref(v_inst_1080_);
v___f_1085_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1085_, 0, v_inst_1082_);
lean_closure_set(v___f_1085_, 1, v_x_1083_);
lean_closure_set(v___f_1085_, 2, v_inst_1080_);
lean_closure_set(v___f_1085_, 3, v_inst_1081_);
lean_closure_set(v___f_1085_, 4, v_toBind_1084_);
v___x_1086_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_1080_, v_inst_1081_);
v___x_1087_ = lean_apply_4(v_toBind_1084_, lean_box(0), lean_box(0), v___x_1086_, v___f_1085_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn(lean_object* v_00_u03b1_1088_, lean_object* v_m_1089_, lean_object* v_inst_1090_, lean_object* v_inst_1091_, lean_object* v_inst_1092_, lean_object* v_x_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg(v_inst_1090_, v_inst_1091_, v_inst_1092_, v_x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0(lean_object* v___x_1095_, lean_object* v___y_1096_, lean_object* v_argIdx_1097_, lean_object* v_newPos_1098_, lean_object* v_cfg_1099_){
_start:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = lean_array_get_borrowed(v___x_1095_, v___y_1096_, v_argIdx_1097_);
lean_inc(v___x_1100_);
v___x_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1100_);
lean_ctor_set(v___x_1101_, 1, v_newPos_1098_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0___boxed(lean_object* v___x_1102_, lean_object* v___y_1103_, lean_object* v_argIdx_1104_, lean_object* v_newPos_1105_, lean_object* v_cfg_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0(v___x_1102_, v___y_1103_, v_argIdx_1104_, v_newPos_1105_, v_cfg_1106_);
lean_dec_ref(v_cfg_1106_);
lean_dec(v_argIdx_1104_);
lean_dec_ref(v___y_1103_);
lean_dec_ref(v___x_1102_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1(lean_object* v___y_1108_, lean_object* v_argIdx_1109_, lean_object* v___x_1110_, lean_object* v_inst_1111_, lean_object* v_x_1112_, lean_object* v_____do__lift_1113_){
_start:
{
lean_object* v___x_1114_; lean_object* v_newPos_1115_; lean_object* v___f_1116_; lean_object* v___x_1117_; 
v___x_1114_ = lean_array_get_size(v___y_1108_);
v_newPos_1115_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_1114_, v_argIdx_1109_, v_____do__lift_1113_);
v___f_1116_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1116_, 0, v___x_1110_);
lean_closure_set(v___f_1116_, 1, v___y_1108_);
lean_closure_set(v___f_1116_, 2, v_argIdx_1109_);
lean_closure_set(v___f_1116_, 3, v_newPos_1115_);
v___x_1117_ = lean_apply_3(v_inst_1111_, lean_box(0), v___f_1116_, v_x_1112_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1___boxed(lean_object* v___y_1118_, lean_object* v_argIdx_1119_, lean_object* v___x_1120_, lean_object* v_inst_1121_, lean_object* v_x_1122_, lean_object* v_____do__lift_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1(v___y_1118_, v_argIdx_1119_, v___x_1120_, v_inst_1121_, v_x_1122_, v_____do__lift_1123_);
lean_dec(v_____do__lift_1123_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2(lean_object* v_argIdx_1127_, lean_object* v___x_1128_, lean_object* v_inst_1129_, lean_object* v_x_1130_, lean_object* v_inst_1131_, lean_object* v_inst_1132_, lean_object* v_toBind_1133_, lean_object* v_e_1134_){
_start:
{
lean_object* v___y_1136_; uint8_t v___x_1140_; 
v___x_1140_ = l_Lean_Expr_isApp(v_e_1134_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; 
v___x_1141_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___closed__0));
v___y_1136_ = v___x_1141_;
goto v___jp_1135_;
}
else
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = l_Lean_Expr_getAppNumArgs(v_e_1134_);
v___x_1143_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1142_, v_e_1134_);
lean_dec(v___x_1142_);
v___y_1136_ = v___x_1143_;
goto v___jp_1135_;
}
v___jp_1135_:
{
lean_object* v___f_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___f_1137_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1137_, 0, v___y_1136_);
lean_closure_set(v___f_1137_, 1, v_argIdx_1127_);
lean_closure_set(v___f_1137_, 2, v___x_1128_);
lean_closure_set(v___f_1137_, 3, v_inst_1129_);
lean_closure_set(v___f_1137_, 4, v_x_1130_);
v___x_1138_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_1131_, v_inst_1132_);
v___x_1139_ = lean_apply_4(v_toBind_1133_, lean_box(0), lean_box(0), v___x_1138_, v___f_1137_);
return v___x_1139_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___boxed(lean_object* v_argIdx_1144_, lean_object* v___x_1145_, lean_object* v_inst_1146_, lean_object* v_x_1147_, lean_object* v_inst_1148_, lean_object* v_inst_1149_, lean_object* v_toBind_1150_, lean_object* v_e_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2(v_argIdx_1144_, v___x_1145_, v_inst_1146_, v_x_1147_, v_inst_1148_, v_inst_1149_, v_toBind_1150_, v_e_1151_);
lean_dec_ref(v_e_1151_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg(lean_object* v_inst_1153_, lean_object* v_inst_1154_, lean_object* v_inst_1155_, lean_object* v_argIdx_1156_, lean_object* v_x_1157_){
_start:
{
lean_object* v_toBind_1158_; lean_object* v___x_1159_; lean_object* v___f_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
v_toBind_1158_ = lean_ctor_get(v_inst_1153_, 1);
lean_inc_n(v_toBind_1158_, 2);
v___x_1159_ = l_Lean_instInhabitedExpr;
lean_inc(v_inst_1154_);
lean_inc_ref(v_inst_1153_);
v___f_1160_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1160_, 0, v_argIdx_1156_);
lean_closure_set(v___f_1160_, 1, v___x_1159_);
lean_closure_set(v___f_1160_, 2, v_inst_1155_);
lean_closure_set(v___f_1160_, 3, v_x_1157_);
lean_closure_set(v___f_1160_, 4, v_inst_1153_);
lean_closure_set(v___f_1160_, 5, v_inst_1154_);
lean_closure_set(v___f_1160_, 6, v_toBind_1158_);
v___x_1161_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_1153_, v_inst_1154_);
v___x_1162_ = lean_apply_4(v_toBind_1158_, lean_box(0), lean_box(0), v___x_1161_, v___f_1160_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg(lean_object* v_00_u03b1_1163_, lean_object* v_m_1164_, lean_object* v_inst_1165_, lean_object* v_inst_1166_, lean_object* v_inst_1167_, lean_object* v_argIdx_1168_, lean_object* v_x_1169_){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg(v_inst_1165_, v_inst_1166_, v_inst_1167_, v_argIdx_1168_, v_x_1169_);
return v___x_1170_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1171_ = l_Lean_SubExpr_Pos_maxChildren;
v___x_1172_ = lean_unsigned_to_nat(2u);
v___x_1173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1172_);
lean_ctor_set(v___x_1173_, 1, v___x_1171_);
return v___x_1173_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default(void){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0, &l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0);
return v___x_1174_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator(void){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default;
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos(lean_object* v_iter_1176_){
_start:
{
lean_object* v_curr_1177_; 
v_curr_1177_ = lean_ctor_get(v_iter_1176_, 0);
lean_inc(v_curr_1177_);
return v_curr_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos___boxed(lean_object* v_iter_1178_){
_start:
{
lean_object* v_res_1179_; 
v_res_1179_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos(v_iter_1178_);
lean_dec_ref(v_iter_1178_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_next(lean_object* v_iter_1180_){
_start:
{
lean_object* v_curr_1181_; lean_object* v_top_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1199_; 
v_curr_1181_ = lean_ctor_get(v_iter_1180_, 0);
v_top_1182_ = lean_ctor_get(v_iter_1180_, 1);
v_isSharedCheck_1199_ = !lean_is_exclusive(v_iter_1180_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1184_ = v_iter_1180_;
v_isShared_1185_ = v_isSharedCheck_1199_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_top_1182_);
lean_inc(v_curr_1181_);
lean_dec(v_iter_1180_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1199_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1186_ = lean_unsigned_to_nat(1u);
v___x_1187_ = lean_nat_add(v_curr_1181_, v___x_1186_);
lean_dec(v_curr_1181_);
v___x_1188_ = lean_nat_dec_eq(v___x_1187_, v_top_1182_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1190_; 
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 0, v___x_1187_);
v___x_1190_ = v___x_1184_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v___x_1187_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_top_1182_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
else
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1197_; 
lean_dec(v___x_1187_);
v___x_1192_ = lean_unsigned_to_nat(2u);
v___x_1193_ = lean_nat_mul(v___x_1192_, v_top_1182_);
v___x_1194_ = l_Lean_SubExpr_Pos_maxChildren;
v___x_1195_ = lean_nat_mul(v___x_1194_, v_top_1182_);
lean_dec(v_top_1182_);
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 1, v___x_1195_);
lean_ctor_set(v___x_1184_, 0, v___x_1193_);
v___x_1197_ = v___x_1184_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1193_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v___x_1195_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__0(lean_object* v_s_1200_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1201_ = lean_box(0);
v___x_1202_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_next(v_s_1200_);
v___x_1203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1201_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
return v___x_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__1(lean_object* v_toPure_1204_, lean_object* v_curr_1205_, lean_object* v_____r_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_apply_2(v_toPure_1204_, lean_box(0), v_curr_1205_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__2(lean_object* v_toPure_1208_, lean_object* v_modifyGet_1209_, lean_object* v___f_1210_, lean_object* v_toBind_1211_, lean_object* v_iter_1212_){
_start:
{
lean_object* v_curr_1213_; lean_object* v___f_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v_curr_1213_ = lean_ctor_get(v_iter_1212_, 0);
lean_inc(v_curr_1213_);
lean_dec_ref(v_iter_1212_);
v___f_1214_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1214_, 0, v_toPure_1208_);
lean_closure_set(v___f_1214_, 1, v_curr_1213_);
v___x_1215_ = lean_apply_2(v_modifyGet_1209_, lean_box(0), v___f_1210_);
v___x_1216_ = lean_apply_4(v_toBind_1211_, lean_box(0), lean_box(0), v___x_1215_, v___f_1214_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg(lean_object* v_inst_1218_, lean_object* v_inst_1219_){
_start:
{
lean_object* v_toApplicative_1220_; lean_object* v_toBind_1221_; lean_object* v_get_1222_; lean_object* v_modifyGet_1223_; lean_object* v_toPure_1224_; lean_object* v___f_1225_; lean_object* v___f_1226_; lean_object* v___x_1227_; 
v_toApplicative_1220_ = lean_ctor_get(v_inst_1218_, 0);
lean_inc_ref(v_toApplicative_1220_);
v_toBind_1221_ = lean_ctor_get(v_inst_1218_, 1);
lean_inc_n(v_toBind_1221_, 2);
lean_dec_ref(v_inst_1218_);
v_get_1222_ = lean_ctor_get(v_inst_1219_, 0);
lean_inc(v_get_1222_);
v_modifyGet_1223_ = lean_ctor_get(v_inst_1219_, 2);
lean_inc(v_modifyGet_1223_);
lean_dec_ref(v_inst_1219_);
v_toPure_1224_ = lean_ctor_get(v_toApplicative_1220_, 1);
lean_inc(v_toPure_1224_);
lean_dec_ref(v_toApplicative_1220_);
v___f_1225_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___closed__0));
v___f_1226_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1226_, 0, v_toPure_1224_);
lean_closure_set(v___f_1226_, 1, v_modifyGet_1223_);
lean_closure_set(v___f_1226_, 2, v___f_1225_);
lean_closure_set(v___f_1226_, 3, v_toBind_1221_);
v___x_1227_ = lean_apply_4(v_toBind_1221_, lean_box(0), lean_box(0), v_get_1222_, v___f_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos(lean_object* v_m_1228_, lean_object* v_inst_1229_, lean_object* v_inst_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg(v_inst_1229_, v_inst_1230_);
return v___x_1231_;
}
}
lean_object* runtime_initialize_Lean_SubExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_PrettyPrinter_Delaborator_SubExpr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_SubExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default = _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default();
lean_mark_persistent(l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default);
l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator = _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator();
lean_mark_persistent(l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_PrettyPrinter_Delaborator_SubExpr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_SubExpr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_PrettyPrinter_Delaborator_SubExpr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_SubExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PrettyPrinter_Delaborator_SubExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_PrettyPrinter_Delaborator_SubExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_PrettyPrinter_Delaborator_SubExpr(builtin);
}
#ifdef __cplusplus
}
#endif
