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
if (lean_obj_tag(v_t_24_) == 0)
{
lean_object* v_size_25_; lean_object* v_k_26_; lean_object* v_v_27_; lean_object* v_l_28_; lean_object* v_r_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_310_; 
v_size_25_ = lean_ctor_get(v_t_24_, 0);
v_k_26_ = lean_ctor_get(v_t_24_, 1);
v_v_27_ = lean_ctor_get(v_t_24_, 2);
v_l_28_ = lean_ctor_get(v_t_24_, 3);
v_r_29_ = lean_ctor_get(v_t_24_, 4);
v_isSharedCheck_310_ = !lean_is_exclusive(v_t_24_);
if (v_isSharedCheck_310_ == 0)
{
v___x_31_ = v_t_24_;
v_isShared_32_ = v_isSharedCheck_310_;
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
v_isShared_32_ = v_isSharedCheck_310_;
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
if (lean_obj_tag(v_l_28_) == 0)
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
lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_114_; 
lean_inc(v_r_42_);
lean_inc(v_v_40_);
lean_inc(v_k_39_);
lean_inc(v_size_38_);
v_isSharedCheck_114_ = !lean_is_exclusive(v_impl_35_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; lean_object* v_unused_116_; lean_object* v_unused_117_; lean_object* v_unused_118_; lean_object* v_unused_119_; 
v_unused_115_ = lean_ctor_get(v_impl_35_, 4);
lean_dec(v_unused_115_);
v_unused_116_ = lean_ctor_get(v_impl_35_, 3);
lean_dec(v_unused_116_);
v_unused_117_ = lean_ctor_get(v_impl_35_, 2);
lean_dec(v_unused_117_);
v_unused_118_ = lean_ctor_get(v_impl_35_, 1);
lean_dec(v_unused_118_);
v_unused_119_ = lean_ctor_get(v_impl_35_, 0);
lean_dec(v_unused_119_);
v___x_52_ = v_impl_35_;
v_isShared_53_ = v_isSharedCheck_114_;
goto v_resetjp_51_;
}
else
{
lean_dec(v_impl_35_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_114_;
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
if (lean_obj_tag(v_l_57_) == 0)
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
v___x_72_ = lean_nat_add(v___y_70_, v___y_71_);
lean_dec(v___y_71_);
lean_dec(v___y_70_);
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
lean_ctor_set(v___x_52_, 3, v___y_69_);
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
lean_ctor_set(v_reuseFailAlloc_77_, 3, v___y_69_);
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
if (lean_obj_tag(v_r_58_) == 0)
{
lean_object* v_size_85_; 
v_size_85_ = lean_ctor_get(v_r_58_, 0);
lean_inc(v_size_85_);
v___y_69_ = v___x_83_;
v___y_70_ = v___x_84_;
v___y_71_ = v_size_85_;
goto v___jp_68_;
}
else
{
lean_object* v___x_86_; 
v___x_86_ = lean_unsigned_to_nat(0u);
v___y_69_ = v___x_83_;
v___y_70_ = v___x_84_;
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
lean_del_object(v___x_31_);
v___x_96_ = lean_nat_add(v___x_36_, v_size_37_);
v___x_97_ = lean_nat_add(v___x_96_, v_size_38_);
lean_dec(v_size_38_);
v___x_98_ = lean_nat_add(v___x_96_, v_size_54_);
lean_dec(v___x_96_);
lean_inc_ref(v_l_28_);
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
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_98_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_113_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_113_, 3, v_l_28_);
lean_ctor_set(v_reuseFailAlloc_113_, 4, v_l_41_);
v___x_100_ = v_reuseFailAlloc_113_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_107_; 
v_isSharedCheck_107_ = !lean_is_exclusive(v_l_28_);
if (v_isSharedCheck_107_ == 0)
{
lean_object* v_unused_108_; lean_object* v_unused_109_; lean_object* v_unused_110_; lean_object* v_unused_111_; lean_object* v_unused_112_; 
v_unused_108_ = lean_ctor_get(v_l_28_, 4);
lean_dec(v_unused_108_);
v_unused_109_ = lean_ctor_get(v_l_28_, 3);
lean_dec(v_unused_109_);
v_unused_110_ = lean_ctor_get(v_l_28_, 2);
lean_dec(v_unused_110_);
v_unused_111_ = lean_ctor_get(v_l_28_, 1);
lean_dec(v_unused_111_);
v_unused_112_ = lean_ctor_get(v_l_28_, 0);
lean_dec(v_unused_112_);
v___x_102_ = v_l_28_;
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
else
{
lean_dec(v_l_28_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_105_; 
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 4, v_r_42_);
lean_ctor_set(v___x_102_, 3, v___x_100_);
lean_ctor_set(v___x_102_, 2, v_v_40_);
lean_ctor_set(v___x_102_, 1, v_k_39_);
lean_ctor_set(v___x_102_, 0, v___x_97_);
v___x_105_ = v___x_102_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_97_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_k_39_);
lean_ctor_set(v_reuseFailAlloc_106_, 2, v_v_40_);
lean_ctor_set(v_reuseFailAlloc_106_, 3, v___x_100_);
lean_ctor_set(v_reuseFailAlloc_106_, 4, v_r_42_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_120_; 
v_l_120_ = lean_ctor_get(v_impl_35_, 3);
lean_inc(v_l_120_);
if (lean_obj_tag(v_l_120_) == 0)
{
lean_object* v_r_121_; lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_146_; 
v_r_121_ = lean_ctor_get(v_impl_35_, 4);
v_k_122_ = lean_ctor_get(v_impl_35_, 1);
v_v_123_ = lean_ctor_get(v_impl_35_, 2);
v_isSharedCheck_146_ = !lean_is_exclusive(v_impl_35_);
if (v_isSharedCheck_146_ == 0)
{
lean_object* v_unused_147_; lean_object* v_unused_148_; 
v_unused_147_ = lean_ctor_get(v_impl_35_, 3);
lean_dec(v_unused_147_);
v_unused_148_ = lean_ctor_get(v_impl_35_, 0);
lean_dec(v_unused_148_);
v___x_125_ = v_impl_35_;
v_isShared_126_ = v_isSharedCheck_146_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_r_121_);
lean_inc(v_v_123_);
lean_inc(v_k_122_);
lean_dec(v_impl_35_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_146_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v_k_127_; lean_object* v_v_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_142_; 
v_k_127_ = lean_ctor_get(v_l_120_, 1);
v_v_128_ = lean_ctor_get(v_l_120_, 2);
v_isSharedCheck_142_ = !lean_is_exclusive(v_l_120_);
if (v_isSharedCheck_142_ == 0)
{
lean_object* v_unused_143_; lean_object* v_unused_144_; lean_object* v_unused_145_; 
v_unused_143_ = lean_ctor_get(v_l_120_, 4);
lean_dec(v_unused_143_);
v_unused_144_ = lean_ctor_get(v_l_120_, 3);
lean_dec(v_unused_144_);
v_unused_145_ = lean_ctor_get(v_l_120_, 0);
lean_dec(v_unused_145_);
v___x_130_ = v_l_120_;
v_isShared_131_ = v_isSharedCheck_142_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_v_128_);
lean_inc(v_k_127_);
lean_dec(v_l_120_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_142_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_132_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_121_, 2);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 4, v_r_121_);
lean_ctor_set(v___x_130_, 3, v_r_121_);
lean_ctor_set(v___x_130_, 2, v_v_27_);
lean_ctor_set(v___x_130_, 1, v_k_26_);
lean_ctor_set(v___x_130_, 0, v___x_36_);
v___x_134_ = v___x_130_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_141_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_141_, 3, v_r_121_);
lean_ctor_set(v_reuseFailAlloc_141_, 4, v_r_121_);
v___x_134_ = v_reuseFailAlloc_141_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_136_; 
lean_inc(v_r_121_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 3, v_r_121_);
lean_ctor_set(v___x_125_, 0, v___x_36_);
v___x_136_ = v___x_125_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_k_122_);
lean_ctor_set(v_reuseFailAlloc_140_, 2, v_v_123_);
lean_ctor_set(v_reuseFailAlloc_140_, 3, v_r_121_);
lean_ctor_set(v_reuseFailAlloc_140_, 4, v_r_121_);
v___x_136_ = v_reuseFailAlloc_140_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
lean_object* v___x_138_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_136_);
lean_ctor_set(v___x_31_, 3, v___x_134_);
lean_ctor_set(v___x_31_, 2, v_v_128_);
lean_ctor_set(v___x_31_, 1, v_k_127_);
lean_ctor_set(v___x_31_, 0, v___x_132_);
v___x_138_ = v___x_31_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v___x_132_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_k_127_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_v_128_);
lean_ctor_set(v_reuseFailAlloc_139_, 3, v___x_134_);
lean_ctor_set(v_reuseFailAlloc_139_, 4, v___x_136_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
}
}
}
else
{
lean_object* v_r_149_; 
v_r_149_ = lean_ctor_get(v_impl_35_, 4);
lean_inc(v_r_149_);
if (lean_obj_tag(v_r_149_) == 0)
{
lean_object* v_k_150_; lean_object* v_v_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_162_; 
v_k_150_ = lean_ctor_get(v_impl_35_, 1);
v_v_151_ = lean_ctor_get(v_impl_35_, 2);
v_isSharedCheck_162_ = !lean_is_exclusive(v_impl_35_);
if (v_isSharedCheck_162_ == 0)
{
lean_object* v_unused_163_; lean_object* v_unused_164_; lean_object* v_unused_165_; 
v_unused_163_ = lean_ctor_get(v_impl_35_, 4);
lean_dec(v_unused_163_);
v_unused_164_ = lean_ctor_get(v_impl_35_, 3);
lean_dec(v_unused_164_);
v_unused_165_ = lean_ctor_get(v_impl_35_, 0);
lean_dec(v_unused_165_);
v___x_153_ = v_impl_35_;
v_isShared_154_ = v_isSharedCheck_162_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_v_151_);
lean_inc(v_k_150_);
lean_dec(v_impl_35_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_162_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; lean_object* v___x_157_; 
v___x_155_ = lean_unsigned_to_nat(3u);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_l_120_);
lean_ctor_set(v___x_153_, 2, v_v_27_);
lean_ctor_set(v___x_153_, 1, v_k_26_);
lean_ctor_set(v___x_153_, 0, v___x_36_);
v___x_157_ = v___x_153_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v_l_120_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v_l_120_);
v___x_157_ = v_reuseFailAlloc_161_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
lean_object* v___x_159_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_r_149_);
lean_ctor_set(v___x_31_, 3, v___x_157_);
lean_ctor_set(v___x_31_, 2, v_v_151_);
lean_ctor_set(v___x_31_, 1, v_k_150_);
lean_ctor_set(v___x_31_, 0, v___x_155_);
v___x_159_ = v___x_31_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_k_150_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_v_151_);
lean_ctor_set(v_reuseFailAlloc_160_, 3, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_160_, 4, v_r_149_);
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
else
{
lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_166_ = lean_unsigned_to_nat(2u);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_impl_35_);
lean_ctor_set(v___x_31_, 3, v_r_149_);
lean_ctor_set(v___x_31_, 0, v___x_166_);
v___x_168_ = v___x_31_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_r_149_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_impl_35_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
}
}
}
else
{
lean_object* v___x_171_; 
lean_dec(v_v_27_);
lean_dec(v_k_26_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 2, v_v_23_);
lean_ctor_set(v___x_31_, 1, v_k_22_);
v___x_171_ = v___x_31_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v_size_25_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_k_22_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_v_23_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_l_28_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_r_29_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
else
{
lean_object* v_impl_173_; lean_object* v___x_174_; 
lean_dec(v_size_25_);
v_impl_173_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_k_22_, v_v_23_, v_l_28_);
v___x_174_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_29_) == 0)
{
lean_object* v_size_175_; lean_object* v_size_176_; lean_object* v_k_177_; lean_object* v_v_178_; lean_object* v_l_179_; lean_object* v_r_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v_size_175_ = lean_ctor_get(v_r_29_, 0);
v_size_176_ = lean_ctor_get(v_impl_173_, 0);
v_k_177_ = lean_ctor_get(v_impl_173_, 1);
v_v_178_ = lean_ctor_get(v_impl_173_, 2);
v_l_179_ = lean_ctor_get(v_impl_173_, 3);
v_r_180_ = lean_ctor_get(v_impl_173_, 4);
lean_inc(v_r_180_);
v___x_181_ = lean_unsigned_to_nat(3u);
v___x_182_ = lean_nat_mul(v___x_181_, v_size_175_);
v___x_183_ = lean_nat_dec_lt(v___x_182_, v_size_176_);
lean_dec(v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_187_; 
lean_dec(v_r_180_);
v___x_184_ = lean_nat_add(v___x_174_, v_size_176_);
v___x_185_ = lean_nat_add(v___x_184_, v_size_175_);
lean_dec(v___x_184_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 3, v_impl_173_);
lean_ctor_set(v___x_31_, 0, v___x_185_);
v___x_187_ = v___x_31_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_188_, 3, v_impl_173_);
lean_ctor_set(v_reuseFailAlloc_188_, 4, v_r_29_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
else
{
lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_254_; 
lean_inc(v_l_179_);
lean_inc(v_v_178_);
lean_inc(v_k_177_);
lean_inc(v_size_176_);
v_isSharedCheck_254_ = !lean_is_exclusive(v_impl_173_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; lean_object* v_unused_256_; lean_object* v_unused_257_; lean_object* v_unused_258_; lean_object* v_unused_259_; 
v_unused_255_ = lean_ctor_get(v_impl_173_, 4);
lean_dec(v_unused_255_);
v_unused_256_ = lean_ctor_get(v_impl_173_, 3);
lean_dec(v_unused_256_);
v_unused_257_ = lean_ctor_get(v_impl_173_, 2);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_impl_173_, 1);
lean_dec(v_unused_258_);
v_unused_259_ = lean_ctor_get(v_impl_173_, 0);
lean_dec(v_unused_259_);
v___x_190_ = v_impl_173_;
v_isShared_191_ = v_isSharedCheck_254_;
goto v_resetjp_189_;
}
else
{
lean_dec(v_impl_173_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_254_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_size_192_; lean_object* v_size_193_; lean_object* v_k_194_; lean_object* v_v_195_; lean_object* v_l_196_; lean_object* v_r_197_; lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_size_192_ = lean_ctor_get(v_l_179_, 0);
v_size_193_ = lean_ctor_get(v_r_180_, 0);
v_k_194_ = lean_ctor_get(v_r_180_, 1);
v_v_195_ = lean_ctor_get(v_r_180_, 2);
v_l_196_ = lean_ctor_get(v_r_180_, 3);
v_r_197_ = lean_ctor_get(v_r_180_, 4);
v___x_198_ = lean_unsigned_to_nat(2u);
v___x_199_ = lean_nat_mul(v___x_198_, v_size_192_);
v___x_200_ = lean_nat_dec_lt(v_size_193_, v___x_199_);
lean_dec(v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_229_; 
lean_inc(v_r_197_);
lean_inc(v_l_196_);
lean_inc(v_v_195_);
lean_inc(v_k_194_);
v_isSharedCheck_229_ = !lean_is_exclusive(v_r_180_);
if (v_isSharedCheck_229_ == 0)
{
lean_object* v_unused_230_; lean_object* v_unused_231_; lean_object* v_unused_232_; lean_object* v_unused_233_; lean_object* v_unused_234_; 
v_unused_230_ = lean_ctor_get(v_r_180_, 4);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_r_180_, 3);
lean_dec(v_unused_231_);
v_unused_232_ = lean_ctor_get(v_r_180_, 2);
lean_dec(v_unused_232_);
v_unused_233_ = lean_ctor_get(v_r_180_, 1);
lean_dec(v_unused_233_);
v_unused_234_ = lean_ctor_get(v_r_180_, 0);
lean_dec(v_unused_234_);
v___x_202_ = v_r_180_;
v_isShared_203_ = v_isSharedCheck_229_;
goto v_resetjp_201_;
}
else
{
lean_dec(v_r_180_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_229_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___y_207_; lean_object* v___y_208_; lean_object* v___y_209_; lean_object* v___x_217_; lean_object* v___y_219_; 
v___x_204_ = lean_nat_add(v___x_174_, v_size_176_);
lean_dec(v_size_176_);
v___x_205_ = lean_nat_add(v___x_204_, v_size_175_);
lean_dec(v___x_204_);
v___x_217_ = lean_nat_add(v___x_174_, v_size_192_);
if (lean_obj_tag(v_l_196_) == 0)
{
lean_object* v_size_227_; 
v_size_227_ = lean_ctor_get(v_l_196_, 0);
lean_inc(v_size_227_);
v___y_219_ = v_size_227_;
goto v___jp_218_;
}
else
{
lean_object* v___x_228_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___y_219_ = v___x_228_;
goto v___jp_218_;
}
v___jp_206_:
{
lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_210_ = lean_nat_add(v___y_208_, v___y_209_);
lean_dec(v___y_209_);
lean_dec(v___y_208_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 4, v_r_29_);
lean_ctor_set(v___x_202_, 3, v_r_197_);
lean_ctor_set(v___x_202_, 2, v_v_27_);
lean_ctor_set(v___x_202_, 1, v_k_26_);
lean_ctor_set(v___x_202_, 0, v___x_210_);
v___x_212_ = v___x_202_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v_r_197_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v_r_29_);
v___x_212_ = v_reuseFailAlloc_216_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_214_; 
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 4, v___x_212_);
lean_ctor_set(v___x_190_, 3, v___y_207_);
lean_ctor_set(v___x_190_, 2, v_v_195_);
lean_ctor_set(v___x_190_, 1, v_k_194_);
lean_ctor_set(v___x_190_, 0, v___x_205_);
v___x_214_ = v___x_190_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_k_194_);
lean_ctor_set(v_reuseFailAlloc_215_, 2, v_v_195_);
lean_ctor_set(v_reuseFailAlloc_215_, 3, v___y_207_);
lean_ctor_set(v_reuseFailAlloc_215_, 4, v___x_212_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
v___jp_218_:
{
lean_object* v___x_220_; lean_object* v___x_222_; 
v___x_220_ = lean_nat_add(v___x_217_, v___y_219_);
lean_dec(v___y_219_);
lean_dec(v___x_217_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_l_196_);
lean_ctor_set(v___x_31_, 3, v_l_179_);
lean_ctor_set(v___x_31_, 2, v_v_178_);
lean_ctor_set(v___x_31_, 1, v_k_177_);
lean_ctor_set(v___x_31_, 0, v___x_220_);
v___x_222_ = v___x_31_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_226_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_226_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_226_, 4, v_l_196_);
v___x_222_ = v_reuseFailAlloc_226_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_223_; 
v___x_223_ = lean_nat_add(v___x_174_, v_size_175_);
if (lean_obj_tag(v_r_197_) == 0)
{
lean_object* v_size_224_; 
v_size_224_ = lean_ctor_get(v_r_197_, 0);
lean_inc(v_size_224_);
v___y_207_ = v___x_222_;
v___y_208_ = v___x_223_;
v___y_209_ = v_size_224_;
goto v___jp_206_;
}
else
{
lean_object* v___x_225_; 
v___x_225_ = lean_unsigned_to_nat(0u);
v___y_207_ = v___x_222_;
v___y_208_ = v___x_223_;
v___y_209_ = v___x_225_;
goto v___jp_206_;
}
}
}
}
}
else
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_240_; 
lean_del_object(v___x_31_);
v___x_235_ = lean_nat_add(v___x_174_, v_size_176_);
lean_dec(v_size_176_);
v___x_236_ = lean_nat_add(v___x_235_, v_size_175_);
lean_dec(v___x_235_);
v___x_237_ = lean_nat_add(v___x_174_, v_size_175_);
v___x_238_ = lean_nat_add(v___x_237_, v_size_193_);
lean_dec(v___x_237_);
lean_inc_ref(v_r_29_);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 4, v_r_29_);
lean_ctor_set(v___x_190_, 3, v_r_180_);
lean_ctor_set(v___x_190_, 2, v_v_27_);
lean_ctor_set(v___x_190_, 1, v_k_26_);
lean_ctor_set(v___x_190_, 0, v___x_238_);
v___x_240_ = v___x_190_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_253_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_253_, 3, v_r_180_);
lean_ctor_set(v_reuseFailAlloc_253_, 4, v_r_29_);
v___x_240_ = v_reuseFailAlloc_253_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_247_; 
v_isSharedCheck_247_ = !lean_is_exclusive(v_r_29_);
if (v_isSharedCheck_247_ == 0)
{
lean_object* v_unused_248_; lean_object* v_unused_249_; lean_object* v_unused_250_; lean_object* v_unused_251_; lean_object* v_unused_252_; 
v_unused_248_ = lean_ctor_get(v_r_29_, 4);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_r_29_, 3);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_r_29_, 2);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_r_29_, 1);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v_r_29_, 0);
lean_dec(v_unused_252_);
v___x_242_ = v_r_29_;
v_isShared_243_ = v_isSharedCheck_247_;
goto v_resetjp_241_;
}
else
{
lean_dec(v_r_29_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_247_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_245_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 4, v___x_240_);
lean_ctor_set(v___x_242_, 3, v_l_179_);
lean_ctor_set(v___x_242_, 2, v_v_178_);
lean_ctor_set(v___x_242_, 1, v_k_177_);
lean_ctor_set(v___x_242_, 0, v___x_236_);
v___x_245_ = v___x_242_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v___x_240_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_260_; 
v_l_260_ = lean_ctor_get(v_impl_173_, 3);
if (lean_obj_tag(v_l_260_) == 0)
{
lean_object* v_r_261_; lean_object* v_k_262_; lean_object* v_v_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_274_; 
lean_inc_ref(v_l_260_);
v_r_261_ = lean_ctor_get(v_impl_173_, 4);
v_k_262_ = lean_ctor_get(v_impl_173_, 1);
v_v_263_ = lean_ctor_get(v_impl_173_, 2);
v_isSharedCheck_274_ = !lean_is_exclusive(v_impl_173_);
if (v_isSharedCheck_274_ == 0)
{
lean_object* v_unused_275_; lean_object* v_unused_276_; 
v_unused_275_ = lean_ctor_get(v_impl_173_, 3);
lean_dec(v_unused_275_);
v_unused_276_ = lean_ctor_get(v_impl_173_, 0);
lean_dec(v_unused_276_);
v___x_265_ = v_impl_173_;
v_isShared_266_ = v_isSharedCheck_274_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_r_261_);
lean_inc(v_v_263_);
lean_inc(v_k_262_);
lean_dec(v_impl_173_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_274_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_267_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_261_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 3, v_r_261_);
lean_ctor_set(v___x_265_, 2, v_v_27_);
lean_ctor_set(v___x_265_, 1, v_k_26_);
lean_ctor_set(v___x_265_, 0, v___x_174_);
v___x_269_ = v___x_265_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_273_, 3, v_r_261_);
lean_ctor_set(v_reuseFailAlloc_273_, 4, v_r_261_);
v___x_269_ = v_reuseFailAlloc_273_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_271_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_269_);
lean_ctor_set(v___x_31_, 3, v_l_260_);
lean_ctor_set(v___x_31_, 2, v_v_263_);
lean_ctor_set(v___x_31_, 1, v_k_262_);
lean_ctor_set(v___x_31_, 0, v___x_267_);
v___x_271_ = v___x_31_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_k_262_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_v_263_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v___x_269_);
v___x_271_ = v_reuseFailAlloc_272_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
return v___x_271_;
}
}
}
}
else
{
lean_object* v_r_277_; 
v_r_277_ = lean_ctor_get(v_impl_173_, 4);
lean_inc(v_r_277_);
if (lean_obj_tag(v_r_277_) == 0)
{
lean_object* v_k_278_; lean_object* v_v_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_302_; 
lean_inc(v_l_260_);
v_k_278_ = lean_ctor_get(v_impl_173_, 1);
v_v_279_ = lean_ctor_get(v_impl_173_, 2);
v_isSharedCheck_302_ = !lean_is_exclusive(v_impl_173_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; lean_object* v_unused_304_; lean_object* v_unused_305_; 
v_unused_303_ = lean_ctor_get(v_impl_173_, 4);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_impl_173_, 3);
lean_dec(v_unused_304_);
v_unused_305_ = lean_ctor_get(v_impl_173_, 0);
lean_dec(v_unused_305_);
v___x_281_ = v_impl_173_;
v_isShared_282_ = v_isSharedCheck_302_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_v_279_);
lean_inc(v_k_278_);
lean_dec(v_impl_173_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_302_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v_k_283_; lean_object* v_v_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_298_; 
v_k_283_ = lean_ctor_get(v_r_277_, 1);
v_v_284_ = lean_ctor_get(v_r_277_, 2);
v_isSharedCheck_298_ = !lean_is_exclusive(v_r_277_);
if (v_isSharedCheck_298_ == 0)
{
lean_object* v_unused_299_; lean_object* v_unused_300_; lean_object* v_unused_301_; 
v_unused_299_ = lean_ctor_get(v_r_277_, 4);
lean_dec(v_unused_299_);
v_unused_300_ = lean_ctor_get(v_r_277_, 3);
lean_dec(v_unused_300_);
v_unused_301_ = lean_ctor_get(v_r_277_, 0);
lean_dec(v_unused_301_);
v___x_286_ = v_r_277_;
v_isShared_287_ = v_isSharedCheck_298_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_v_284_);
lean_inc(v_k_283_);
lean_dec(v_r_277_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_298_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v___x_288_; lean_object* v___x_290_; 
v___x_288_ = lean_unsigned_to_nat(3u);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 4, v_l_260_);
lean_ctor_set(v___x_286_, 3, v_l_260_);
lean_ctor_set(v___x_286_, 2, v_v_279_);
lean_ctor_set(v___x_286_, 1, v_k_278_);
lean_ctor_set(v___x_286_, 0, v___x_174_);
v___x_290_ = v___x_286_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_k_278_);
lean_ctor_set(v_reuseFailAlloc_297_, 2, v_v_279_);
lean_ctor_set(v_reuseFailAlloc_297_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_297_, 4, v_l_260_);
v___x_290_ = v_reuseFailAlloc_297_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
lean_object* v___x_292_; 
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 4, v_l_260_);
lean_ctor_set(v___x_281_, 2, v_v_27_);
lean_ctor_set(v___x_281_, 1, v_k_26_);
lean_ctor_set(v___x_281_, 0, v___x_174_);
v___x_292_ = v___x_281_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_296_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_296_, 3, v_l_260_);
lean_ctor_set(v_reuseFailAlloc_296_, 4, v_l_260_);
v___x_292_ = v_reuseFailAlloc_296_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
lean_object* v___x_294_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v___x_292_);
lean_ctor_set(v___x_31_, 3, v___x_290_);
lean_ctor_set(v___x_31_, 2, v_v_284_);
lean_ctor_set(v___x_31_, 1, v_k_283_);
lean_ctor_set(v___x_31_, 0, v___x_288_);
v___x_294_ = v___x_31_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v_k_283_);
lean_ctor_set(v_reuseFailAlloc_295_, 2, v_v_284_);
lean_ctor_set(v_reuseFailAlloc_295_, 3, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_295_, 4, v___x_292_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
}
}
}
}
else
{
lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_306_ = lean_unsigned_to_nat(2u);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 4, v_r_277_);
lean_ctor_set(v___x_31_, 3, v_impl_173_);
lean_ctor_set(v___x_31_, 0, v___x_306_);
v___x_308_ = v___x_31_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v_impl_173_);
lean_ctor_set(v_reuseFailAlloc_309_, 4, v_r_277_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = lean_unsigned_to_nat(1u);
v___x_312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v_k_22_);
lean_ctor_set(v___x_312_, 2, v_v_23_);
lean_ctor_set(v___x_312_, 3, v_t_24_);
lean_ctor_set(v___x_312_, 4, v_t_24_);
return v___x_312_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(lean_object* v_t_313_, lean_object* v_k_314_){
_start:
{
if (lean_obj_tag(v_t_313_) == 0)
{
lean_object* v_k_315_; lean_object* v_v_316_; lean_object* v_l_317_; lean_object* v_r_318_; uint8_t v___x_319_; 
v_k_315_ = lean_ctor_get(v_t_313_, 1);
v_v_316_ = lean_ctor_get(v_t_313_, 2);
v_l_317_ = lean_ctor_get(v_t_313_, 3);
v_r_318_ = lean_ctor_get(v_t_313_, 4);
v___x_319_ = lean_nat_dec_lt(v_k_314_, v_k_315_);
if (v___x_319_ == 0)
{
uint8_t v___x_320_; 
v___x_320_ = lean_nat_dec_eq(v_k_314_, v_k_315_);
if (v___x_320_ == 0)
{
v_t_313_ = v_r_318_;
goto _start;
}
else
{
lean_object* v___x_322_; 
lean_inc(v_v_316_);
v___x_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_322_, 0, v_v_316_);
return v___x_322_;
}
}
else
{
v_t_313_ = v_l_317_;
goto _start;
}
}
else
{
lean_object* v___x_324_; 
v___x_324_ = lean_box(0);
return v___x_324_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg___boxed(lean_object* v_t_325_, lean_object* v_k_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(v_t_325_, v_k_326_);
lean_dec(v_k_326_);
lean_dec(v_t_325_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt(lean_object* v_optionsPerPos_328_, lean_object* v_pos_329_, lean_object* v_name_330_, lean_object* v_value_331_){
_start:
{
lean_object* v___y_333_; lean_object* v___x_336_; 
v___x_336_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(v_optionsPerPos_328_, v_pos_329_);
if (lean_obj_tag(v___x_336_) == 0)
{
lean_object* v___x_337_; 
v___x_337_ = l_Lean_Options_empty;
v___y_333_ = v___x_337_;
goto v___jp_332_;
}
else
{
lean_object* v_val_338_; 
v_val_338_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_val_338_);
lean_dec_ref_known(v___x_336_, 1);
v___y_333_ = v_val_338_;
goto v___jp_332_;
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = l_Lean_Options_set___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__0(v___y_333_, v_name_330_, v_value_331_);
v___x_335_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_pos_329_, v___x_334_, v_optionsPerPos_328_);
return v___x_335_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1(lean_object* v_00_u03b2_339_, lean_object* v_k_340_, lean_object* v_v_341_, lean_object* v_t_342_, lean_object* v_hl_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__1___redArg(v_k_340_, v_v_341_, v_t_342_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2(lean_object* v_00_u03b4_345_, lean_object* v_t_346_, lean_object* v_k_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___redArg(v_t_346_, v_k_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2___boxed(lean_object* v_00_u03b4_349_, lean_object* v_t_350_, lean_object* v_k_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_insertAt_spec__2(v_00_u03b4_349_, v_t_350_, v_k_351_);
lean_dec(v_k_351_);
lean_dec(v_t_350_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(lean_object* v_b_u2082_353_, lean_object* v___f_354_, lean_object* v_x_355_){
_start:
{
if (lean_obj_tag(v_x_355_) == 0)
{
lean_object* v___x_356_; 
lean_dec_ref(v___f_354_);
v___x_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_356_, 0, v_b_u2082_353_);
return v___x_356_;
}
else
{
lean_object* v_val_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_365_; 
v_val_357_ = lean_ctor_get(v_x_355_, 0);
v_isSharedCheck_365_ = !lean_is_exclusive(v_x_355_);
if (v_isSharedCheck_365_ == 0)
{
v___x_359_ = v_x_355_;
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_val_357_);
lean_dec(v_x_355_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_361_ = l_Lean_Options_mergeBy(v___f_354_, v_val_357_, v_b_u2082_353_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v___x_361_);
v___x_363_ = v___x_359_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_361_);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0(lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_dv_368_){
_start:
{
lean_inc_ref(v_dv_368_);
return v_dv_368_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0___boxed(lean_object* v_x_369_, lean_object* v_x_370_, lean_object* v_dv_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__0(v_x_369_, v_x_370_, v_dv_371_);
lean_dec_ref(v_dv_371_);
lean_dec_ref(v_x_370_);
lean_dec(v_x_369_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(lean_object* v_b_u2082_374_, lean_object* v_k_375_, lean_object* v_t_376_){
_start:
{
lean_object* v___f_377_; 
v___f_377_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___closed__0));
if (lean_obj_tag(v_t_376_) == 0)
{
lean_object* v_size_378_; lean_object* v_k_379_; lean_object* v_v_380_; lean_object* v_l_381_; lean_object* v_r_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_398_; 
v_size_378_ = lean_ctor_get(v_t_376_, 0);
v_k_379_ = lean_ctor_get(v_t_376_, 1);
v_v_380_ = lean_ctor_get(v_t_376_, 2);
v_l_381_ = lean_ctor_get(v_t_376_, 3);
v_r_382_ = lean_ctor_get(v_t_376_, 4);
v_isSharedCheck_398_ = !lean_is_exclusive(v_t_376_);
if (v_isSharedCheck_398_ == 0)
{
v___x_384_ = v_t_376_;
v_isShared_385_ = v_isSharedCheck_398_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_r_382_);
lean_inc(v_l_381_);
lean_inc(v_v_380_);
lean_inc(v_k_379_);
lean_inc(v_size_378_);
lean_dec(v_t_376_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_398_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
uint8_t v___x_386_; 
v___x_386_ = lean_nat_dec_lt(v_k_375_, v_k_379_);
if (v___x_386_ == 0)
{
uint8_t v___x_387_; 
v___x_387_ = lean_nat_dec_eq(v_k_375_, v_k_379_);
if (v___x_387_ == 0)
{
lean_object* v_impl_388_; lean_object* v___x_389_; 
lean_del_object(v___x_384_);
lean_dec(v_size_378_);
v_impl_388_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_b_u2082_374_, v_k_375_, v_r_382_);
v___x_389_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_379_, v_v_380_, v_l_381_, v_impl_388_);
return v___x_389_;
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v_val_392_; lean_object* v___x_394_; 
lean_dec(v_k_379_);
v___x_390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_390_, 0, v_v_380_);
v___x_391_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(v_b_u2082_374_, v___f_377_, v___x_390_);
v_val_392_ = lean_ctor_get(v___x_391_, 0);
lean_inc(v_val_392_);
lean_dec(v___x_391_);
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 2, v_val_392_);
lean_ctor_set(v___x_384_, 1, v_k_375_);
v___x_394_ = v___x_384_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_size_378_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_k_375_);
lean_ctor_set(v_reuseFailAlloc_395_, 2, v_val_392_);
lean_ctor_set(v_reuseFailAlloc_395_, 3, v_l_381_);
lean_ctor_set(v_reuseFailAlloc_395_, 4, v_r_382_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
else
{
lean_object* v_impl_396_; lean_object* v___x_397_; 
lean_del_object(v___x_384_);
lean_dec(v_size_378_);
v_impl_396_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_b_u2082_374_, v_k_375_, v_l_381_);
v___x_397_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_379_, v_v_380_, v_impl_396_, v_r_382_);
return v___x_397_;
}
}
}
else
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v_val_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_399_ = lean_box(0);
v___x_400_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg___lam__1(v_b_u2082_374_, v___f_377_, v___x_399_);
v_val_401_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_val_401_);
lean_dec(v___x_400_);
v___x_402_ = lean_unsigned_to_nat(1u);
v___x_403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
lean_ctor_set(v___x_403_, 1, v_k_375_);
lean_ctor_set(v___x_403_, 2, v_val_401_);
lean_ctor_set(v___x_403_, 3, v_t_376_);
lean_ctor_set(v___x_403_, 4, v_t_376_);
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(lean_object* v_init_404_, lean_object* v_x_405_){
_start:
{
if (lean_obj_tag(v_x_405_) == 0)
{
lean_object* v_k_406_; lean_object* v_v_407_; lean_object* v_l_408_; lean_object* v_r_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v_k_406_ = lean_ctor_get(v_x_405_, 1);
lean_inc(v_k_406_);
v_v_407_ = lean_ctor_get(v_x_405_, 2);
lean_inc(v_v_407_);
v_l_408_ = lean_ctor_get(v_x_405_, 3);
lean_inc(v_l_408_);
v_r_409_ = lean_ctor_get(v_x_405_, 4);
lean_inc(v_r_409_);
lean_dec_ref_known(v_x_405_, 5);
v___x_410_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(v_init_404_, v_l_408_);
v___x_411_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_v_407_, v_k_406_, v___x_410_);
v_init_404_ = v___x_411_;
v_x_405_ = v_r_409_;
goto _start;
}
else
{
return v_init_404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge(lean_object* v_t_u2081_413_, lean_object* v_t_u2082_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(v_t_u2081_413_, v_t_u2082_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0(lean_object* v_b_u2082_416_, lean_object* v_k_417_, lean_object* v_t_418_, lean_object* v_hl_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__0___redArg(v_b_u2082_416_, v_k_417_, v_t_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1(lean_object* v_init_421_, lean_object* v_t_422_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_PrettyPrinter_Delaborator_OptionsPerPos_merge_spec__1_spec__1(v_init_421_, v_t_422_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg___lam__0(lean_object* v_toPure_424_, lean_object* v_____do__lift_425_){
_start:
{
lean_object* v_expr_426_; lean_object* v___x_427_; 
v_expr_426_ = lean_ctor_get(v_____do__lift_425_, 0);
lean_inc_ref(v_expr_426_);
lean_dec_ref(v_____do__lift_425_);
v___x_427_ = lean_apply_2(v_toPure_424_, lean_box(0), v_expr_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(lean_object* v_inst_428_, lean_object* v_inst_429_){
_start:
{
lean_object* v_toApplicative_430_; lean_object* v_toBind_431_; lean_object* v_toPure_432_; lean_object* v___f_433_; lean_object* v___x_434_; 
v_toApplicative_430_ = lean_ctor_get(v_inst_428_, 0);
lean_inc_ref(v_toApplicative_430_);
v_toBind_431_ = lean_ctor_get(v_inst_428_, 1);
lean_inc(v_toBind_431_);
lean_dec_ref(v_inst_428_);
v_toPure_432_ = lean_ctor_get(v_toApplicative_430_, 1);
lean_inc(v_toPure_432_);
lean_dec_ref(v_toApplicative_430_);
v___f_433_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg___lam__0), 2, 1);
lean_closure_set(v___f_433_, 0, v_toPure_432_);
v___x_434_ = lean_apply_4(v_toBind_431_, lean_box(0), lean_box(0), v_inst_429_, v___f_433_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr(lean_object* v_m_435_, lean_object* v_inst_436_, lean_object* v_inst_437_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_436_, v_inst_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg___lam__0(lean_object* v_toPure_439_, lean_object* v_____do__lift_440_){
_start:
{
lean_object* v_pos_441_; lean_object* v___x_442_; 
v_pos_441_ = lean_ctor_get(v_____do__lift_440_, 1);
lean_inc(v_pos_441_);
lean_dec_ref(v_____do__lift_440_);
v___x_442_ = lean_apply_2(v_toPure_439_, lean_box(0), v_pos_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(lean_object* v_inst_443_, lean_object* v_inst_444_){
_start:
{
lean_object* v_toApplicative_445_; lean_object* v_toBind_446_; lean_object* v_toPure_447_; lean_object* v___f_448_; lean_object* v___x_449_; 
v_toApplicative_445_ = lean_ctor_get(v_inst_443_, 0);
lean_inc_ref(v_toApplicative_445_);
v_toBind_446_ = lean_ctor_get(v_inst_443_, 1);
lean_inc(v_toBind_446_);
lean_dec_ref(v_inst_443_);
v_toPure_447_ = lean_ctor_get(v_toApplicative_445_, 1);
lean_inc(v_toPure_447_);
lean_dec_ref(v_toApplicative_445_);
v___f_448_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg___lam__0), 2, 1);
lean_closure_set(v___f_448_, 0, v_toPure_447_);
v___x_449_ = lean_apply_4(v_toBind_446_, lean_box(0), lean_box(0), v_inst_444_, v___f_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos(lean_object* v_m_450_, lean_object* v_inst_451_, lean_object* v_inst_452_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_451_, v_inst_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0(lean_object* v_childIdx_454_, lean_object* v_child_455_, lean_object* v_cfg_456_){
_start:
{
lean_object* v_pos_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_465_; 
v_pos_457_ = lean_ctor_get(v_cfg_456_, 1);
v_isSharedCheck_465_ = !lean_is_exclusive(v_cfg_456_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; 
v_unused_466_ = lean_ctor_get(v_cfg_456_, 0);
lean_dec(v_unused_466_);
v___x_459_ = v_cfg_456_;
v_isShared_460_ = v_isSharedCheck_465_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_pos_457_);
lean_dec(v_cfg_456_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_465_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v___x_461_; lean_object* v___x_463_; 
v___x_461_ = l_Lean_SubExpr_Pos_push(v_pos_457_, v_childIdx_454_);
lean_dec(v_pos_457_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 1, v___x_461_);
lean_ctor_set(v___x_459_, 0, v_child_455_);
v___x_463_ = v___x_459_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_child_455_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v___x_461_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0___boxed(lean_object* v_childIdx_467_, lean_object* v_child_468_, lean_object* v_cfg_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0(v_childIdx_467_, v_child_468_, v_cfg_469_);
lean_dec(v_childIdx_467_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(lean_object* v_inst_471_, lean_object* v_child_472_, lean_object* v_childIdx_473_, lean_object* v_x_474_){
_start:
{
lean_object* v___f_475_; lean_object* v___x_476_; 
v___f_475_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_475_, 0, v_childIdx_473_);
lean_closure_set(v___f_475_, 1, v_child_472_);
v___x_476_ = lean_apply_3(v_inst_471_, lean_box(0), v___f_475_, v_x_474_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_descend(lean_object* v_00_u03b1_477_, lean_object* v_m_478_, lean_object* v_inst_479_, lean_object* v_child_480_, lean_object* v_childIdx_481_, lean_object* v_x_482_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_479_, v_child_480_, v_childIdx_481_, v_x_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0(lean_object* v_inst_484_, lean_object* v_x_485_, lean_object* v_____do__lift_486_){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_487_ = l_Lean_Expr_appFn_x21(v_____do__lift_486_);
v___x_488_ = lean_unsigned_to_nat(0u);
v___x_489_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_484_, v___x_487_, v___x_488_, v_x_485_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0___boxed(lean_object* v_inst_490_, lean_object* v_x_491_, lean_object* v_____do__lift_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0(v_inst_490_, v_x_491_, v_____do__lift_492_);
lean_dec_ref(v_____do__lift_492_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_inst_496_, lean_object* v_x_497_){
_start:
{
lean_object* v_toBind_498_; lean_object* v___f_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v_toBind_498_ = lean_ctor_get(v_inst_494_, 1);
lean_inc(v_toBind_498_);
v___f_499_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_499_, 0, v_inst_496_);
lean_closure_set(v___f_499_, 1, v_x_497_);
v___x_500_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_494_, v_inst_495_);
v___x_501_ = lean_apply_4(v_toBind_498_, lean_box(0), lean_box(0), v___x_500_, v___f_499_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn(lean_object* v_00_u03b1_502_, lean_object* v_m_503_, lean_object* v_inst_504_, lean_object* v_inst_505_, lean_object* v_inst_506_, lean_object* v_x_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(v_inst_504_, v_inst_505_, v_inst_506_, v_x_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0(lean_object* v_inst_509_, lean_object* v_x_510_, lean_object* v_____do__lift_511_){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_512_ = l_Lean_Expr_appArg_x21(v_____do__lift_511_);
v___x_513_ = lean_unsigned_to_nat(1u);
v___x_514_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_509_, v___x_512_, v___x_513_, v_x_510_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0___boxed(lean_object* v_inst_515_, lean_object* v_x_516_, lean_object* v_____do__lift_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0(v_inst_515_, v_x_516_, v_____do__lift_517_);
lean_dec_ref(v_____do__lift_517_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(lean_object* v_inst_519_, lean_object* v_inst_520_, lean_object* v_inst_521_, lean_object* v_x_522_){
_start:
{
lean_object* v_toBind_523_; lean_object* v___f_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_toBind_523_ = lean_ctor_get(v_inst_519_, 1);
lean_inc(v_toBind_523_);
v___f_524_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_524_, 0, v_inst_521_);
lean_closure_set(v___f_524_, 1, v_x_522_);
v___x_525_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_519_, v_inst_520_);
v___x_526_ = lean_apply_4(v_toBind_523_, lean_box(0), lean_box(0), v___x_525_, v___f_524_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg(lean_object* v_00_u03b1_527_, lean_object* v_m_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_x_532_){
_start:
{
lean_object* v___x_533_; 
v___x_533_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(v_inst_529_, v_inst_530_, v_inst_531_, v_x_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__0(lean_object* v_inst_534_, lean_object* v_x_535_, lean_object* v_____do__lift_536_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = l_Lean_SubExpr_Pos_typeCoord;
v___x_538_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_534_, v_____do__lift_536_, v___x_537_, v_x_535_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__1(lean_object* v_inst_539_, lean_object* v_toBind_540_, lean_object* v___f_541_, lean_object* v_____do__lift_542_){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_543_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_543_, 0, v_____do__lift_542_);
v___x_544_ = lean_apply_2(v_inst_539_, lean_box(0), v___x_543_);
v___x_545_ = lean_apply_4(v_toBind_540_, lean_box(0), lean_box(0), v___x_544_, v___f_541_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg(lean_object* v_inst_546_, lean_object* v_inst_547_, lean_object* v_inst_548_, lean_object* v_inst_549_, lean_object* v_x_550_){
_start:
{
lean_object* v_toBind_551_; lean_object* v___f_552_; lean_object* v___f_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v_toBind_551_ = lean_ctor_get(v_inst_546_, 1);
lean_inc_n(v_toBind_551_, 2);
v___f_552_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__0), 3, 2);
lean_closure_set(v___f_552_, 0, v_inst_548_);
lean_closure_set(v___f_552_, 1, v_x_550_);
v___f_553_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg___lam__1), 4, 3);
lean_closure_set(v___f_553_, 0, v_inst_549_);
lean_closure_set(v___f_553_, 1, v_toBind_551_);
lean_closure_set(v___f_553_, 2, v___f_552_);
v___x_554_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_546_, v_inst_547_);
v___x_555_ = lean_apply_4(v_toBind_551_, lean_box(0), lean_box(0), v___x_554_, v___f_553_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withType(lean_object* v_00_u03b1_556_, lean_object* v_m_557_, lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_inst_560_, lean_object* v_inst_561_, lean_object* v_x_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withType___redArg(v_inst_558_, v_inst_559_, v_inst_560_, v_inst_561_, v_x_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__0(lean_object* v_xa_564_, lean_object* v_inst_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_acc_568_){
_start:
{
lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_569_ = lean_apply_1(v_xa_564_, v_acc_568_);
v___x_570_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(v_inst_565_, v_inst_566_, v_inst_567_, v___x_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1(lean_object* v_xf_571_, lean_object* v_inst_572_, lean_object* v_inst_573_, lean_object* v_inst_574_, lean_object* v_xa_575_, lean_object* v_toBind_576_, lean_object* v___f_577_, lean_object* v_____do__lift_578_){
_start:
{
uint8_t v___x_579_; 
v___x_579_ = l_Lean_Expr_isApp(v_____do__lift_578_);
if (v___x_579_ == 0)
{
lean_dec(v___f_577_);
lean_dec(v_toBind_576_);
lean_dec(v_xa_575_);
lean_dec(v_inst_574_);
lean_dec(v_inst_573_);
lean_dec_ref(v_inst_572_);
return v_xf_571_;
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
lean_inc(v_inst_574_);
lean_inc(v_inst_573_);
lean_inc_ref(v_inst_572_);
v___x_580_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(v_inst_572_, v_inst_573_, v_inst_574_, v_xf_571_, v_xa_575_);
v___x_581_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(v_inst_572_, v_inst_573_, v_inst_574_, v___x_580_);
v___x_582_ = lean_apply_4(v_toBind_576_, lean_box(0), lean_box(0), v___x_581_, v___f_577_);
return v___x_582_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1___boxed(lean_object* v_xf_583_, lean_object* v_inst_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_xa_587_, lean_object* v_toBind_588_, lean_object* v___f_589_, lean_object* v_____do__lift_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1(v_xf_583_, v_inst_584_, v_inst_585_, v_inst_586_, v_xa_587_, v_toBind_588_, v___f_589_, v_____do__lift_590_);
lean_dec_ref(v_____do__lift_590_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(lean_object* v_inst_592_, lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_xf_595_, lean_object* v_xa_596_){
_start:
{
lean_object* v_toBind_597_; lean_object* v___f_598_; lean_object* v___f_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v_toBind_597_ = lean_ctor_get(v_inst_592_, 1);
lean_inc_n(v_toBind_597_, 2);
lean_inc(v_inst_594_);
lean_inc_n(v_inst_593_, 2);
lean_inc_ref_n(v_inst_592_, 2);
lean_inc(v_xa_596_);
v___f_598_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__0), 5, 4);
lean_closure_set(v___f_598_, 0, v_xa_596_);
lean_closure_set(v___f_598_, 1, v_inst_592_);
lean_closure_set(v___f_598_, 2, v_inst_593_);
lean_closure_set(v___f_598_, 3, v_inst_594_);
v___f_599_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_599_, 0, v_xf_595_);
lean_closure_set(v___f_599_, 1, v_inst_592_);
lean_closure_set(v___f_599_, 2, v_inst_593_);
lean_closure_set(v___f_599_, 3, v_inst_594_);
lean_closure_set(v___f_599_, 4, v_xa_596_);
lean_closure_set(v___f_599_, 5, v_toBind_597_);
lean_closure_set(v___f_599_, 6, v___f_598_);
v___x_600_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_592_, v_inst_593_);
v___x_601_ = lean_apply_4(v_toBind_597_, lean_box(0), lean_box(0), v___x_600_, v___f_599_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs(lean_object* v_00_u03b1_602_, lean_object* v_m_603_, lean_object* v_inst_604_, lean_object* v_inst_605_, lean_object* v_inst_606_, lean_object* v_xf_607_, lean_object* v_xa_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFnArgs___redArg(v_inst_604_, v_inst_605_, v_inst_606_, v_xf_607_, v_xa_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__0(lean_object* v_xa_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_inst_613_, lean_object* v_acc_614_){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = lean_apply_1(v_xa_610_, v_acc_614_);
v___x_616_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppArg___redArg(v_inst_611_, v_inst_612_, v_inst_613_, v___x_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1(lean_object* v_maxArgs_617_, lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_inst_620_, lean_object* v_xf_621_, lean_object* v_xa_622_, lean_object* v_toBind_623_, lean_object* v___f_624_, lean_object* v_____do__lift_625_){
_start:
{
lean_object* v_zero_626_; uint8_t v_isZero_627_; 
v_zero_626_ = lean_unsigned_to_nat(0u);
v_isZero_627_ = lean_nat_dec_eq(v_maxArgs_617_, v_zero_626_);
if (v_isZero_627_ == 0)
{
if (lean_obj_tag(v_____do__lift_625_) == 5)
{
lean_object* v_one_628_; lean_object* v_n_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v_one_628_ = lean_unsigned_to_nat(1u);
v_n_629_ = lean_nat_sub(v_maxArgs_617_, v_one_628_);
lean_inc(v_inst_620_);
lean_inc(v_inst_619_);
lean_inc_ref(v_inst_618_);
v___x_630_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(v_inst_618_, v_inst_619_, v_inst_620_, v_n_629_, v_xf_621_, v_xa_622_);
v___x_631_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withAppFn___redArg(v_inst_618_, v_inst_619_, v_inst_620_, v___x_630_);
v___x_632_ = lean_apply_4(v_toBind_623_, lean_box(0), lean_box(0), v___x_631_, v___f_624_);
return v___x_632_;
}
else
{
lean_dec(v___f_624_);
lean_dec(v_toBind_623_);
lean_dec(v_xa_622_);
lean_dec(v_inst_620_);
lean_dec(v_inst_619_);
lean_dec_ref(v_inst_618_);
return v_xf_621_;
}
}
else
{
lean_dec(v___f_624_);
lean_dec(v_toBind_623_);
lean_dec(v_xa_622_);
lean_dec(v_inst_620_);
lean_dec(v_inst_619_);
lean_dec_ref(v_inst_618_);
return v_xf_621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1___boxed(lean_object* v_maxArgs_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_xf_637_, lean_object* v_xa_638_, lean_object* v_toBind_639_, lean_object* v___f_640_, lean_object* v_____do__lift_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1(v_maxArgs_633_, v_inst_634_, v_inst_635_, v_inst_636_, v_xf_637_, v_xa_638_, v_toBind_639_, v___f_640_, v_____do__lift_641_);
lean_dec_ref(v_____do__lift_641_);
lean_dec(v_maxArgs_633_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(lean_object* v_inst_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_maxArgs_646_, lean_object* v_xf_647_, lean_object* v_xa_648_){
_start:
{
lean_object* v_toBind_649_; lean_object* v___f_650_; lean_object* v___f_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v_toBind_649_ = lean_ctor_get(v_inst_643_, 1);
lean_inc_n(v_toBind_649_, 2);
lean_inc(v_inst_645_);
lean_inc_n(v_inst_644_, 2);
lean_inc_ref_n(v_inst_643_, 2);
lean_inc(v_xa_648_);
v___f_650_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__0), 5, 4);
lean_closure_set(v___f_650_, 0, v_xa_648_);
lean_closure_set(v___f_650_, 1, v_inst_643_);
lean_closure_set(v___f_650_, 2, v_inst_644_);
lean_closure_set(v___f_650_, 3, v_inst_645_);
v___f_651_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_651_, 0, v_maxArgs_646_);
lean_closure_set(v___f_651_, 1, v_inst_643_);
lean_closure_set(v___f_651_, 2, v_inst_644_);
lean_closure_set(v___f_651_, 3, v_inst_645_);
lean_closure_set(v___f_651_, 4, v_xf_647_);
lean_closure_set(v___f_651_, 5, v_xa_648_);
lean_closure_set(v___f_651_, 6, v_toBind_649_);
lean_closure_set(v___f_651_, 7, v___f_650_);
v___x_652_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_643_, v_inst_644_);
v___x_653_ = lean_apply_4(v_toBind_649_, lean_box(0), lean_box(0), v___x_652_, v___f_651_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs(lean_object* v_00_u03b1_654_, lean_object* v_m_655_, lean_object* v_inst_656_, lean_object* v_inst_657_, lean_object* v_inst_658_, lean_object* v_maxArgs_659_, lean_object* v_xf_660_, lean_object* v_xa_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFnArgs___redArg(v_inst_656_, v_inst_657_, v_inst_658_, v_maxArgs_659_, v_xf_660_, v_xa_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0(lean_object* v___y_663_, lean_object* v_e_664_, lean_object* v_newPos_665_, lean_object* v_cfg_666_){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = l_Lean_Expr_getBoundedAppFn(v___y_663_, v_e_664_);
v___x_668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_667_);
lean_ctor_set(v___x_668_, 1, v_newPos_665_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0___boxed(lean_object* v___y_669_, lean_object* v_e_670_, lean_object* v_newPos_671_, lean_object* v_cfg_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0(v___y_669_, v_e_670_, v_newPos_671_, v_cfg_672_);
lean_dec_ref(v_cfg_672_);
lean_dec_ref(v_e_670_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1(lean_object* v___y_674_, lean_object* v_e_675_, lean_object* v_inst_676_, lean_object* v_xf_677_, lean_object* v_____do__lift_678_){
_start:
{
lean_object* v_newPos_679_; lean_object* v___f_680_; lean_object* v___x_681_; 
v_newPos_679_ = l_Lean_SubExpr_Pos_pushNaryFn(v___y_674_, v_____do__lift_678_);
v___f_680_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_680_, 0, v___y_674_);
lean_closure_set(v___f_680_, 1, v_e_675_);
lean_closure_set(v___f_680_, 2, v_newPos_679_);
v___x_681_ = lean_apply_3(v_inst_676_, lean_box(0), v___f_680_, v_xf_677_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1___boxed(lean_object* v___y_682_, lean_object* v_e_683_, lean_object* v_inst_684_, lean_object* v_xf_685_, lean_object* v_____do__lift_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1(v___y_682_, v_e_683_, v_inst_684_, v_xf_685_, v_____do__lift_686_);
lean_dec(v_____do__lift_686_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__2(lean_object* v_inst_688_, lean_object* v_xf_689_, lean_object* v_inst_690_, lean_object* v_inst_691_, lean_object* v_toBind_692_, lean_object* v_maxArgs_693_, lean_object* v_e_694_){
_start:
{
lean_object* v___y_696_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_700_ = l_Lean_Expr_getAppNumArgs(v_e_694_);
v___x_701_ = lean_nat_dec_le(v_maxArgs_693_, v___x_700_);
if (v___x_701_ == 0)
{
lean_dec(v_maxArgs_693_);
v___y_696_ = v___x_700_;
goto v___jp_695_;
}
else
{
lean_dec(v___x_700_);
v___y_696_ = v_maxArgs_693_;
goto v___jp_695_;
}
v___jp_695_:
{
lean_object* v___f_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___f_697_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_697_, 0, v___y_696_);
lean_closure_set(v___f_697_, 1, v_e_694_);
lean_closure_set(v___f_697_, 2, v_inst_688_);
lean_closure_set(v___f_697_, 3, v_xf_689_);
v___x_698_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_690_, v_inst_691_);
v___x_699_ = lean_apply_4(v_toBind_692_, lean_box(0), lean_box(0), v___x_698_, v___f_697_);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg(lean_object* v_inst_702_, lean_object* v_inst_703_, lean_object* v_inst_704_, lean_object* v_maxArgs_705_, lean_object* v_xf_706_){
_start:
{
lean_object* v_toBind_707_; lean_object* v___f_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v_toBind_707_ = lean_ctor_get(v_inst_702_, 1);
lean_inc_n(v_toBind_707_, 2);
lean_inc(v_inst_703_);
lean_inc_ref(v_inst_702_);
v___f_708_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg___lam__2), 7, 6);
lean_closure_set(v___f_708_, 0, v_inst_704_);
lean_closure_set(v___f_708_, 1, v_xf_706_);
lean_closure_set(v___f_708_, 2, v_inst_702_);
lean_closure_set(v___f_708_, 3, v_inst_703_);
lean_closure_set(v___f_708_, 4, v_toBind_707_);
lean_closure_set(v___f_708_, 5, v_maxArgs_705_);
v___x_709_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_702_, v_inst_703_);
v___x_710_ = lean_apply_4(v_toBind_707_, lean_box(0), lean_box(0), v___x_709_, v___f_708_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn(lean_object* v_00_u03b1_711_, lean_object* v_m_712_, lean_object* v_inst_713_, lean_object* v_inst_714_, lean_object* v_inst_715_, lean_object* v_maxArgs_716_, lean_object* v_xf_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBoundedAppFn___redArg(v_inst_713_, v_inst_714_, v_inst_715_, v_maxArgs_716_, v_xf_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0(lean_object* v_inst_719_, lean_object* v_x_720_, lean_object* v_____do__lift_721_){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_722_ = l_Lean_Expr_bindingDomain_x21(v_____do__lift_721_);
v___x_723_ = lean_unsigned_to_nat(0u);
v___x_724_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_719_, v___x_722_, v___x_723_, v_x_720_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0___boxed(lean_object* v_inst_725_, lean_object* v_x_726_, lean_object* v_____do__lift_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0(v_inst_725_, v_x_726_, v_____do__lift_727_);
lean_dec_ref(v_____do__lift_727_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg(lean_object* v_inst_729_, lean_object* v_inst_730_, lean_object* v_inst_731_, lean_object* v_x_732_){
_start:
{
lean_object* v_toBind_733_; lean_object* v___f_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v_toBind_733_ = lean_ctor_get(v_inst_729_, 1);
lean_inc(v_toBind_733_);
v___f_734_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_734_, 0, v_inst_731_);
lean_closure_set(v___f_734_, 1, v_x_732_);
v___x_735_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_729_, v_inst_730_);
v___x_736_ = lean_apply_4(v_toBind_733_, lean_box(0), lean_box(0), v___x_735_, v___f_734_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain(lean_object* v_00_u03b1_737_, lean_object* v_m_738_, lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_x_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingDomain___redArg(v_inst_739_, v_inst_740_, v_inst_741_, v_x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0(lean_object* v_e_744_, lean_object* v_fvar_745_, lean_object* v_x_746_, lean_object* v_inst_747_, lean_object* v_b_748_){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_749_ = l_Lean_Expr_bindingBody_x21(v_e_744_);
v___x_750_ = lean_expr_instantiate1(v___x_749_, v_fvar_745_);
lean_dec_ref(v___x_749_);
v___x_751_ = lean_unsigned_to_nat(1u);
v___x_752_ = lean_apply_1(v_x_746_, v_b_748_);
v___x_753_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_747_, v___x_750_, v___x_751_, v___x_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0___boxed(lean_object* v_e_754_, lean_object* v_fvar_755_, lean_object* v_x_756_, lean_object* v_inst_757_, lean_object* v_b_758_){
_start:
{
lean_object* v_res_759_; 
v_res_759_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0(v_e_754_, v_fvar_755_, v_x_756_, v_inst_757_, v_b_758_);
lean_dec_ref(v_fvar_755_);
lean_dec_ref(v_e_754_);
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__1(lean_object* v_e_760_, lean_object* v_x_761_, lean_object* v_inst_762_, lean_object* v_v_763_, lean_object* v_toBind_764_, lean_object* v_fvar_765_){
_start:
{
lean_object* v___f_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
lean_inc_ref(v_fvar_765_);
v___f_766_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_766_, 0, v_e_760_);
lean_closure_set(v___f_766_, 1, v_fvar_765_);
lean_closure_set(v___f_766_, 2, v_x_761_);
lean_closure_set(v___f_766_, 3, v_inst_762_);
v___x_767_ = lean_apply_1(v_v_763_, v_fvar_765_);
v___x_768_ = lean_apply_4(v_toBind_764_, lean_box(0), lean_box(0), v___x_767_, v___f_766_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__2(lean_object* v_x_769_, lean_object* v_inst_770_, lean_object* v_v_771_, lean_object* v_toBind_772_, lean_object* v_inst_773_, lean_object* v_inst_774_, lean_object* v_n_775_, lean_object* v_e_776_){
_start:
{
lean_object* v___f_777_; uint8_t v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; lean_object* v___x_781_; 
lean_inc_ref(v_e_776_);
v___f_777_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__1), 6, 5);
lean_closure_set(v___f_777_, 0, v_e_776_);
lean_closure_set(v___f_777_, 1, v_x_769_);
lean_closure_set(v___f_777_, 2, v_inst_770_);
lean_closure_set(v___f_777_, 3, v_v_771_);
lean_closure_set(v___f_777_, 4, v_toBind_772_);
v___x_778_ = l_Lean_Expr_binderInfo(v_e_776_);
v___x_779_ = l_Lean_Expr_bindingDomain_x21(v_e_776_);
lean_dec_ref(v_e_776_);
v___x_780_ = 0;
v___x_781_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_773_, v_inst_774_, v_n_775_, v___x_778_, v___x_779_, v___f_777_, v___x_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(lean_object* v_inst_782_, lean_object* v_inst_783_, lean_object* v_inst_784_, lean_object* v_inst_785_, lean_object* v_n_786_, lean_object* v_v_787_, lean_object* v_x_788_){
_start:
{
lean_object* v_toBind_789_; lean_object* v___f_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v_toBind_789_ = lean_ctor_get(v_inst_782_, 1);
lean_inc_n(v_toBind_789_, 2);
lean_inc_ref(v_inst_782_);
v___f_790_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg___lam__2), 8, 7);
lean_closure_set(v___f_790_, 0, v_x_788_);
lean_closure_set(v___f_790_, 1, v_inst_784_);
lean_closure_set(v___f_790_, 2, v_v_787_);
lean_closure_set(v___f_790_, 3, v_toBind_789_);
lean_closure_set(v___f_790_, 4, v_inst_785_);
lean_closure_set(v___f_790_, 5, v_inst_782_);
lean_closure_set(v___f_790_, 6, v_n_786_);
v___x_791_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_782_, v_inst_783_);
v___x_792_ = lean_apply_4(v_toBind_789_, lean_box(0), lean_box(0), v___x_791_, v___f_790_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27(lean_object* v_00_u03b1_793_, lean_object* v_m_794_, lean_object* v_inst_795_, lean_object* v_inst_796_, lean_object* v_inst_797_, lean_object* v_inst_798_, lean_object* v_00_u03b2_799_, lean_object* v_n_800_, lean_object* v_v_801_, lean_object* v_x_802_){
_start:
{
lean_object* v___x_803_; 
v___x_803_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(v_inst_795_, v_inst_796_, v_inst_797_, v_inst_798_, v_n_800_, v_v_801_, v_x_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0(lean_object* v_x_804_, lean_object* v_x_805_){
_start:
{
lean_inc(v_x_804_);
return v_x_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0___boxed(lean_object* v_x_806_, lean_object* v_x_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0(v_x_806_, v_x_807_);
lean_dec(v_x_806_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1(lean_object* v_toPure_809_, lean_object* v_x_810_){
_start:
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = lean_box(0);
v___x_812_ = lean_apply_2(v_toPure_809_, lean_box(0), v___x_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1___boxed(lean_object* v_toPure_813_, lean_object* v_x_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1(v_toPure_813_, v_x_814_);
lean_dec_ref(v_x_814_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg(lean_object* v_inst_816_, lean_object* v_inst_817_, lean_object* v_inst_818_, lean_object* v_inst_819_, lean_object* v_n_820_, lean_object* v_x_821_){
_start:
{
lean_object* v_toApplicative_822_; lean_object* v_toPure_823_; lean_object* v___f_824_; lean_object* v___f_825_; lean_object* v___x_826_; 
v_toApplicative_822_ = lean_ctor_get(v_inst_816_, 0);
v_toPure_823_ = lean_ctor_get(v_toApplicative_822_, 1);
v___f_824_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_824_, 0, v_x_821_);
lean_inc(v_toPure_823_);
v___f_825_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_825_, 0, v_toPure_823_);
v___x_826_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody_x27___redArg(v_inst_816_, v_inst_817_, v_inst_818_, v_inst_819_, v_n_820_, v___f_825_, v___f_824_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody(lean_object* v_00_u03b1_827_, lean_object* v_m_828_, lean_object* v_inst_829_, lean_object* v_inst_830_, lean_object* v_inst_831_, lean_object* v_inst_832_, lean_object* v_n_833_, lean_object* v_x_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withBindingBody___redArg(v_inst_829_, v_inst_830_, v_inst_831_, v_inst_832_, v_n_833_, v_x_834_);
return v___x_835_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_839_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_840_ = lean_unsigned_to_nat(34u);
v___x_841_ = lean_unsigned_to_nat(110u);
v___x_842_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__1));
v___x_843_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_844_ = l_mkPanicMessageWithDecl(v___x_843_, v___x_842_, v___x_841_, v___x_840_, v___x_839_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0(lean_object* v_inst_845_, lean_object* v_x_846_, lean_object* v___x_847_, lean_object* v_____x_848_){
_start:
{
if (lean_obj_tag(v_____x_848_) == 11)
{
lean_object* v_struct_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v_struct_849_ = lean_ctor_get(v_____x_848_, 2);
lean_inc_ref(v_struct_849_);
lean_dec_ref_known(v_____x_848_, 3);
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_845_, v_struct_849_, v___x_850_, v_x_846_);
return v___x_851_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; 
lean_dec_ref(v_____x_848_);
lean_dec(v_x_846_);
lean_dec(v_inst_845_);
v___x_852_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__3);
v___x_853_ = l_panic___redArg(v___x_847_, v___x_852_);
return v___x_853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___boxed(lean_object* v_inst_854_, lean_object* v_x_855_, lean_object* v___x_856_, lean_object* v_____x_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0(v_inst_854_, v_x_855_, v___x_856_, v_____x_857_);
lean_dec(v___x_856_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg(lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v_inst_861_, lean_object* v_inst_862_, lean_object* v_x_863_){
_start:
{
lean_object* v_toBind_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___f_867_; lean_object* v___x_868_; 
v_toBind_864_ = lean_ctor_get(v_inst_860_, 1);
lean_inc(v_toBind_864_);
lean_inc_ref(v_inst_860_);
v___x_865_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_860_, v_inst_861_);
v___x_866_ = l_instInhabitedOfMonad___redArg(v_inst_860_, v_inst_859_);
v___f_867_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_867_, 0, v_inst_862_);
lean_closure_set(v___f_867_, 1, v_x_863_);
lean_closure_set(v___f_867_, 2, v___x_866_);
v___x_868_ = lean_apply_4(v_toBind_864_, lean_box(0), lean_box(0), v___x_865_, v___f_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj(lean_object* v_00_u03b1_869_, lean_object* v_inst_870_, lean_object* v_m_871_, lean_object* v_inst_872_, lean_object* v_inst_873_, lean_object* v_inst_874_, lean_object* v_x_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg(v_inst_870_, v_inst_872_, v_inst_873_, v_inst_874_, v_x_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__0(lean_object* v_expr_877_, lean_object* v_ctx_878_){
_start:
{
lean_object* v_pos_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_886_; 
v_pos_879_ = lean_ctor_get(v_ctx_878_, 1);
v_isSharedCheck_886_ = !lean_is_exclusive(v_ctx_878_);
if (v_isSharedCheck_886_ == 0)
{
lean_object* v_unused_887_; 
v_unused_887_ = lean_ctor_get(v_ctx_878_, 0);
lean_dec(v_unused_887_);
v___x_881_ = v_ctx_878_;
v_isShared_882_ = v_isSharedCheck_886_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_pos_879_);
lean_dec(v_ctx_878_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_886_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_884_; 
if (v_isShared_882_ == 0)
{
lean_ctor_set(v___x_881_, 0, v_expr_877_);
v___x_884_ = v___x_881_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_expr_877_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_pos_879_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_889_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_890_ = lean_unsigned_to_nat(33u);
v___x_891_ = lean_unsigned_to_nat(114u);
v___x_892_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__0));
v___x_893_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_894_ = l_mkPanicMessageWithDecl(v___x_893_, v___x_892_, v___x_891_, v___x_890_, v___x_889_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1(lean_object* v_inst_895_, lean_object* v_x_896_, lean_object* v___x_897_, lean_object* v_____x_898_){
_start:
{
if (lean_obj_tag(v_____x_898_) == 10)
{
lean_object* v_expr_899_; lean_object* v___f_900_; lean_object* v___x_901_; 
v_expr_899_ = lean_ctor_get(v_____x_898_, 1);
lean_inc_ref(v_expr_899_);
lean_dec_ref_known(v_____x_898_, 2);
v___f_900_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__0), 2, 1);
lean_closure_set(v___f_900_, 0, v_expr_899_);
v___x_901_ = lean_apply_3(v_inst_895_, lean_box(0), v___f_900_, v_x_896_);
return v___x_901_;
}
else
{
lean_object* v___x_902_; lean_object* v___x_903_; 
lean_dec_ref(v_____x_898_);
lean_dec(v_x_896_);
lean_dec(v_inst_895_);
v___x_902_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___closed__1);
v___x_903_ = l_panic___redArg(v___x_897_, v___x_902_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___boxed(lean_object* v_inst_904_, lean_object* v_x_905_, lean_object* v___x_906_, lean_object* v_____x_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1(v_inst_904_, v_x_905_, v___x_906_, v_____x_907_);
lean_dec(v___x_906_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg(lean_object* v_inst_909_, lean_object* v_inst_910_, lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_x_913_){
_start:
{
lean_object* v_toBind_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___f_917_; lean_object* v___x_918_; 
v_toBind_914_ = lean_ctor_get(v_inst_910_, 1);
lean_inc(v_toBind_914_);
lean_inc_ref(v_inst_910_);
v___x_915_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_910_, v_inst_911_);
v___x_916_ = l_instInhabitedOfMonad___redArg(v_inst_910_, v_inst_909_);
v___f_917_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_917_, 0, v_inst_912_);
lean_closure_set(v___f_917_, 1, v_x_913_);
lean_closure_set(v___f_917_, 2, v___x_916_);
v___x_918_ = lean_apply_4(v_toBind_914_, lean_box(0), lean_box(0), v___x_915_, v___f_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr(lean_object* v_00_u03b1_919_, lean_object* v_inst_920_, lean_object* v_m_921_, lean_object* v_inst_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_x_925_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withMDataExpr___redArg(v_inst_920_, v_inst_922_, v_inst_923_, v_inst_924_, v_x_925_);
return v___x_926_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_928_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_929_ = lean_unsigned_to_nat(38u);
v___x_930_ = lean_unsigned_to_nat(118u);
v___x_931_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__0));
v___x_932_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_933_ = l_mkPanicMessageWithDecl(v___x_932_, v___x_931_, v___x_930_, v___x_929_, v___x_928_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0(lean_object* v_inst_934_, lean_object* v_x_935_, lean_object* v___x_936_, lean_object* v_____x_937_){
_start:
{
if (lean_obj_tag(v_____x_937_) == 8)
{
lean_object* v_type_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v_type_938_ = lean_ctor_get(v_____x_937_, 1);
lean_inc_ref(v_type_938_);
lean_dec_ref_known(v_____x_937_, 4);
v___x_939_ = lean_unsigned_to_nat(0u);
v___x_940_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_934_, v_type_938_, v___x_939_, v_x_935_);
return v___x_940_;
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; 
lean_dec_ref(v_____x_937_);
lean_dec(v_x_935_);
lean_dec(v_inst_934_);
v___x_941_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___closed__1);
v___x_942_ = l_panic___redArg(v___x_936_, v___x_941_);
return v___x_942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___boxed(lean_object* v_inst_943_, lean_object* v_x_944_, lean_object* v___x_945_, lean_object* v_____x_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0(v_inst_943_, v_x_944_, v___x_945_, v_____x_946_);
lean_dec(v___x_945_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg(lean_object* v_inst_948_, lean_object* v_inst_949_, lean_object* v_inst_950_, lean_object* v_inst_951_, lean_object* v_x_952_){
_start:
{
lean_object* v_toBind_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___f_956_; lean_object* v___x_957_; 
v_toBind_953_ = lean_ctor_get(v_inst_949_, 1);
lean_inc(v_toBind_953_);
lean_inc_ref(v_inst_949_);
v___x_954_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_949_, v_inst_950_);
v___x_955_ = l_instInhabitedOfMonad___redArg(v_inst_949_, v_inst_948_);
v___f_956_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_956_, 0, v_inst_951_);
lean_closure_set(v___f_956_, 1, v_x_952_);
lean_closure_set(v___f_956_, 2, v___x_955_);
v___x_957_ = lean_apply_4(v_toBind_953_, lean_box(0), lean_box(0), v___x_954_, v___f_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType(lean_object* v_00_u03b1_958_, lean_object* v_inst_959_, lean_object* v_m_960_, lean_object* v_inst_961_, lean_object* v_inst_962_, lean_object* v_inst_963_, lean_object* v_x_964_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetVarType___redArg(v_inst_959_, v_inst_961_, v_inst_962_, v_inst_963_, v_x_964_);
return v___x_965_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_967_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_968_ = lean_unsigned_to_nat(38u);
v___x_969_ = lean_unsigned_to_nat(122u);
v___x_970_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__0));
v___x_971_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_972_ = l_mkPanicMessageWithDecl(v___x_971_, v___x_970_, v___x_969_, v___x_968_, v___x_967_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0(lean_object* v_inst_973_, lean_object* v_x_974_, lean_object* v___x_975_, lean_object* v_____x_976_){
_start:
{
if (lean_obj_tag(v_____x_976_) == 8)
{
lean_object* v_value_977_; lean_object* v___x_978_; lean_object* v___x_979_; 
v_value_977_ = lean_ctor_get(v_____x_976_, 2);
lean_inc_ref(v_value_977_);
lean_dec_ref_known(v_____x_976_, 4);
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_973_, v_value_977_, v___x_978_, v_x_974_);
return v___x_979_;
}
else
{
lean_object* v___x_980_; lean_object* v___x_981_; 
lean_dec_ref(v_____x_976_);
lean_dec(v_x_974_);
lean_dec(v_inst_973_);
v___x_980_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___closed__1);
v___x_981_ = l_panic___redArg(v___x_975_, v___x_980_);
return v___x_981_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___boxed(lean_object* v_inst_982_, lean_object* v_x_983_, lean_object* v___x_984_, lean_object* v_____x_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0(v_inst_982_, v_x_983_, v___x_984_, v_____x_985_);
lean_dec(v___x_984_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg(lean_object* v_inst_987_, lean_object* v_inst_988_, lean_object* v_inst_989_, lean_object* v_inst_990_, lean_object* v_x_991_){
_start:
{
lean_object* v_toBind_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___f_995_; lean_object* v___x_996_; 
v_toBind_992_ = lean_ctor_get(v_inst_988_, 1);
lean_inc(v_toBind_992_);
lean_inc_ref(v_inst_988_);
v___x_993_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_988_, v_inst_989_);
v___x_994_ = l_instInhabitedOfMonad___redArg(v_inst_988_, v_inst_987_);
v___f_995_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_995_, 0, v_inst_990_);
lean_closure_set(v___f_995_, 1, v_x_991_);
lean_closure_set(v___f_995_, 2, v___x_994_);
v___x_996_ = lean_apply_4(v_toBind_992_, lean_box(0), lean_box(0), v___x_993_, v___f_995_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue(lean_object* v_00_u03b1_997_, lean_object* v_inst_998_, lean_object* v_m_999_, lean_object* v_inst_1000_, lean_object* v_inst_1001_, lean_object* v_inst_1002_, lean_object* v_x_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetValue___redArg(v_inst_998_, v_inst_1000_, v_inst_1001_, v_inst_1002_, v_x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0(lean_object* v_body_1005_, lean_object* v_inst_1006_, lean_object* v_x_1007_, lean_object* v_fvar_1008_){
_start:
{
lean_object* v_b_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v_b_1009_ = lean_expr_instantiate1(v_body_1005_, v_fvar_1008_);
v___x_1010_ = lean_unsigned_to_nat(2u);
v___x_1011_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_descend___redArg(v_inst_1006_, v_b_1009_, v___x_1010_, v_x_1007_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0___boxed(lean_object* v_body_1012_, lean_object* v_inst_1013_, lean_object* v_x_1014_, lean_object* v_fvar_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0(v_body_1012_, v_inst_1013_, v_x_1014_, v_fvar_1015_);
lean_dec_ref(v_fvar_1015_);
lean_dec_ref(v_body_1012_);
return v_res_1016_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1018_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__2));
v___x_1019_ = lean_unsigned_to_nat(43u);
v___x_1020_ = lean_unsigned_to_nat(126u);
v___x_1021_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__0));
v___x_1022_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withProj___redArg___lam__0___closed__0));
v___x_1023_ = l_mkPanicMessageWithDecl(v___x_1022_, v___x_1021_, v___x_1020_, v___x_1019_, v___x_1018_);
return v___x_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1(lean_object* v_inst_1024_, lean_object* v_x_1025_, lean_object* v_inst_1026_, lean_object* v_inst_1027_, lean_object* v___x_1028_, lean_object* v_____x_1029_){
_start:
{
if (lean_obj_tag(v_____x_1029_) == 8)
{
lean_object* v_declName_1030_; lean_object* v_type_1031_; lean_object* v_value_1032_; lean_object* v_body_1033_; uint8_t v_nondep_1034_; lean_object* v___f_1035_; uint8_t v___x_1036_; lean_object* v___x_1037_; 
v_declName_1030_ = lean_ctor_get(v_____x_1029_, 0);
lean_inc(v_declName_1030_);
v_type_1031_ = lean_ctor_get(v_____x_1029_, 1);
lean_inc_ref(v_type_1031_);
v_value_1032_ = lean_ctor_get(v_____x_1029_, 2);
lean_inc_ref(v_value_1032_);
v_body_1033_ = lean_ctor_get(v_____x_1029_, 3);
lean_inc_ref(v_body_1033_);
v_nondep_1034_ = lean_ctor_get_uint8(v_____x_1029_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_____x_1029_, 4);
v___f_1035_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1035_, 0, v_body_1033_);
lean_closure_set(v___f_1035_, 1, v_inst_1024_);
lean_closure_set(v___f_1035_, 2, v_x_1025_);
v___x_1036_ = 0;
v___x_1037_ = l_Lean_Meta_withLetDecl___redArg(v_inst_1026_, v_inst_1027_, v_declName_1030_, v_type_1031_, v_value_1032_, v___f_1035_, v_nondep_1034_, v___x_1036_);
return v___x_1037_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
lean_dec_ref(v_____x_1029_);
lean_dec_ref(v_inst_1027_);
lean_dec_ref(v_inst_1026_);
lean_dec(v_x_1025_);
lean_dec(v_inst_1024_);
v___x_1038_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1, &l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___closed__1);
v___x_1039_ = l_panic___redArg(v___x_1028_, v___x_1038_);
return v___x_1039_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___boxed(lean_object* v_inst_1040_, lean_object* v_x_1041_, lean_object* v_inst_1042_, lean_object* v_inst_1043_, lean_object* v___x_1044_, lean_object* v_____x_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1(v_inst_1040_, v_x_1041_, v_inst_1042_, v_inst_1043_, v___x_1044_, v_____x_1045_);
lean_dec(v___x_1044_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg(lean_object* v_inst_1047_, lean_object* v_inst_1048_, lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_inst_1051_, lean_object* v_x_1052_){
_start:
{
lean_object* v_toBind_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___f_1056_; lean_object* v___x_1057_; 
v_toBind_1053_ = lean_ctor_get(v_inst_1048_, 1);
lean_inc(v_toBind_1053_);
lean_inc_ref_n(v_inst_1048_, 2);
v___x_1054_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_1048_, v_inst_1049_);
v___x_1055_ = l_instInhabitedOfMonad___redArg(v_inst_1048_, v_inst_1047_);
v___f_1056_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1056_, 0, v_inst_1050_);
lean_closure_set(v___f_1056_, 1, v_x_1052_);
lean_closure_set(v___f_1056_, 2, v_inst_1051_);
lean_closure_set(v___f_1056_, 3, v_inst_1048_);
lean_closure_set(v___f_1056_, 4, v___x_1055_);
v___x_1057_ = lean_apply_4(v_toBind_1053_, lean_box(0), lean_box(0), v___x_1054_, v___f_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody(lean_object* v_00_u03b1_1058_, lean_object* v_inst_1059_, lean_object* v_m_1060_, lean_object* v_inst_1061_, lean_object* v_inst_1062_, lean_object* v_inst_1063_, lean_object* v_inst_1064_, lean_object* v_x_1065_){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withLetBody___redArg(v_inst_1059_, v_inst_1061_, v_inst_1062_, v_inst_1063_, v_inst_1064_, v_x_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0(lean_object* v_e_1067_, lean_object* v_newPos_1068_, lean_object* v_cfg_1069_){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = l_Lean_Expr_getAppFn(v_e_1067_);
v___x_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1070_);
lean_ctor_set(v___x_1071_, 1, v_newPos_1068_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0___boxed(lean_object* v_e_1072_, lean_object* v_newPos_1073_, lean_object* v_cfg_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0(v_e_1072_, v_newPos_1073_, v_cfg_1074_);
lean_dec_ref(v_cfg_1074_);
lean_dec_ref(v_e_1072_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1(lean_object* v_e_1076_, lean_object* v_inst_1077_, lean_object* v_x_1078_, lean_object* v_____do__lift_1079_){
_start:
{
lean_object* v___x_1080_; lean_object* v_newPos_1081_; lean_object* v___f_1082_; lean_object* v___x_1083_; 
v___x_1080_ = l_Lean_Expr_getAppNumArgs(v_e_1076_);
v_newPos_1081_ = l_Lean_SubExpr_Pos_pushNaryFn(v___x_1080_, v_____do__lift_1079_);
lean_dec(v___x_1080_);
v___f_1082_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1082_, 0, v_e_1076_);
lean_closure_set(v___f_1082_, 1, v_newPos_1081_);
v___x_1083_ = lean_apply_3(v_inst_1077_, lean_box(0), v___f_1082_, v_x_1078_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1___boxed(lean_object* v_e_1084_, lean_object* v_inst_1085_, lean_object* v_x_1086_, lean_object* v_____do__lift_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1(v_e_1084_, v_inst_1085_, v_x_1086_, v_____do__lift_1087_);
lean_dec(v_____do__lift_1087_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__2(lean_object* v_inst_1089_, lean_object* v_x_1090_, lean_object* v_inst_1091_, lean_object* v_inst_1092_, lean_object* v_toBind_1093_, lean_object* v_e_1094_){
_start:
{
lean_object* v___f_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___f_1095_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1095_, 0, v_e_1094_);
lean_closure_set(v___f_1095_, 1, v_inst_1089_);
lean_closure_set(v___f_1095_, 2, v_x_1090_);
v___x_1096_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_1091_, v_inst_1092_);
v___x_1097_ = lean_apply_4(v_toBind_1093_, lean_box(0), lean_box(0), v___x_1096_, v___f_1095_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg(lean_object* v_inst_1098_, lean_object* v_inst_1099_, lean_object* v_inst_1100_, lean_object* v_x_1101_){
_start:
{
lean_object* v_toBind_1102_; lean_object* v___f_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v_toBind_1102_ = lean_ctor_get(v_inst_1098_, 1);
lean_inc_n(v_toBind_1102_, 2);
lean_inc(v_inst_1099_);
lean_inc_ref(v_inst_1098_);
v___f_1103_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1103_, 0, v_inst_1100_);
lean_closure_set(v___f_1103_, 1, v_x_1101_);
lean_closure_set(v___f_1103_, 2, v_inst_1098_);
lean_closure_set(v___f_1103_, 3, v_inst_1099_);
lean_closure_set(v___f_1103_, 4, v_toBind_1102_);
v___x_1104_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_1098_, v_inst_1099_);
v___x_1105_ = lean_apply_4(v_toBind_1102_, lean_box(0), lean_box(0), v___x_1104_, v___f_1103_);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn(lean_object* v_00_u03b1_1106_, lean_object* v_m_1107_, lean_object* v_inst_1108_, lean_object* v_inst_1109_, lean_object* v_inst_1110_, lean_object* v_x_1111_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryFn___redArg(v_inst_1108_, v_inst_1109_, v_inst_1110_, v_x_1111_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0(lean_object* v___x_1113_, lean_object* v___y_1114_, lean_object* v_argIdx_1115_, lean_object* v_newPos_1116_, lean_object* v_cfg_1117_){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1118_ = lean_array_get_borrowed(v___x_1113_, v___y_1114_, v_argIdx_1115_);
lean_inc(v___x_1118_);
v___x_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
lean_ctor_set(v___x_1119_, 1, v_newPos_1116_);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0___boxed(lean_object* v___x_1120_, lean_object* v___y_1121_, lean_object* v_argIdx_1122_, lean_object* v_newPos_1123_, lean_object* v_cfg_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0(v___x_1120_, v___y_1121_, v_argIdx_1122_, v_newPos_1123_, v_cfg_1124_);
lean_dec_ref(v_cfg_1124_);
lean_dec(v_argIdx_1122_);
lean_dec_ref(v___y_1121_);
lean_dec_ref(v___x_1120_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1(lean_object* v___y_1126_, lean_object* v_argIdx_1127_, lean_object* v___x_1128_, lean_object* v_inst_1129_, lean_object* v_x_1130_, lean_object* v_____do__lift_1131_){
_start:
{
lean_object* v___x_1132_; lean_object* v_newPos_1133_; lean_object* v___f_1134_; lean_object* v___x_1135_; 
v___x_1132_ = lean_array_get_size(v___y_1126_);
v_newPos_1133_ = l_Lean_SubExpr_Pos_pushNaryArg(v___x_1132_, v_argIdx_1127_, v_____do__lift_1131_);
v___f_1134_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1134_, 0, v___x_1128_);
lean_closure_set(v___f_1134_, 1, v___y_1126_);
lean_closure_set(v___f_1134_, 2, v_argIdx_1127_);
lean_closure_set(v___f_1134_, 3, v_newPos_1133_);
v___x_1135_ = lean_apply_3(v_inst_1129_, lean_box(0), v___f_1134_, v_x_1130_);
return v___x_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1___boxed(lean_object* v___y_1136_, lean_object* v_argIdx_1137_, lean_object* v___x_1138_, lean_object* v_inst_1139_, lean_object* v_x_1140_, lean_object* v_____do__lift_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1(v___y_1136_, v_argIdx_1137_, v___x_1138_, v_inst_1139_, v_x_1140_, v_____do__lift_1141_);
lean_dec(v_____do__lift_1141_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2(lean_object* v_argIdx_1145_, lean_object* v___x_1146_, lean_object* v_inst_1147_, lean_object* v_x_1148_, lean_object* v_inst_1149_, lean_object* v_inst_1150_, lean_object* v_toBind_1151_, lean_object* v_e_1152_){
_start:
{
lean_object* v___y_1154_; uint8_t v___x_1158_; 
v___x_1158_ = l_Lean_Expr_isApp(v_e_1152_);
if (v___x_1158_ == 0)
{
lean_object* v___x_1159_; 
v___x_1159_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___closed__0));
v___y_1154_ = v___x_1159_;
goto v___jp_1153_;
}
else
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1160_ = l_Lean_Expr_getAppNumArgs(v_e_1152_);
v___x_1161_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1160_, v_e_1152_);
lean_dec(v___x_1160_);
v___y_1154_ = v___x_1161_;
goto v___jp_1153_;
}
v___jp_1153_:
{
lean_object* v___f_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___f_1155_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1155_, 0, v___y_1154_);
lean_closure_set(v___f_1155_, 1, v_argIdx_1145_);
lean_closure_set(v___f_1155_, 2, v___x_1146_);
lean_closure_set(v___f_1155_, 3, v_inst_1147_);
lean_closure_set(v___f_1155_, 4, v_x_1148_);
v___x_1156_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getPos___redArg(v_inst_1149_, v_inst_1150_);
v___x_1157_ = lean_apply_4(v_toBind_1151_, lean_box(0), lean_box(0), v___x_1156_, v___f_1155_);
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___boxed(lean_object* v_argIdx_1162_, lean_object* v___x_1163_, lean_object* v_inst_1164_, lean_object* v_x_1165_, lean_object* v_inst_1166_, lean_object* v_inst_1167_, lean_object* v_toBind_1168_, lean_object* v_e_1169_){
_start:
{
lean_object* v_res_1170_; 
v_res_1170_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2(v_argIdx_1162_, v___x_1163_, v_inst_1164_, v_x_1165_, v_inst_1166_, v_inst_1167_, v_toBind_1168_, v_e_1169_);
lean_dec_ref(v_e_1169_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg(lean_object* v_inst_1171_, lean_object* v_inst_1172_, lean_object* v_inst_1173_, lean_object* v_argIdx_1174_, lean_object* v_x_1175_){
_start:
{
lean_object* v_toBind_1176_; lean_object* v___x_1177_; lean_object* v___f_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v_toBind_1176_ = lean_ctor_get(v_inst_1171_, 1);
lean_inc_n(v_toBind_1176_, 2);
v___x_1177_ = l_Lean_instInhabitedExpr;
lean_inc(v_inst_1172_);
lean_inc_ref(v_inst_1171_);
v___f_1178_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_1178_, 0, v_argIdx_1174_);
lean_closure_set(v___f_1178_, 1, v___x_1177_);
lean_closure_set(v___f_1178_, 2, v_inst_1173_);
lean_closure_set(v___f_1178_, 3, v_x_1175_);
lean_closure_set(v___f_1178_, 4, v_inst_1171_);
lean_closure_set(v___f_1178_, 5, v_inst_1172_);
lean_closure_set(v___f_1178_, 6, v_toBind_1176_);
v___x_1179_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_getExpr___redArg(v_inst_1171_, v_inst_1172_);
v___x_1180_ = lean_apply_4(v_toBind_1176_, lean_box(0), lean_box(0), v___x_1179_, v___f_1178_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg(lean_object* v_00_u03b1_1181_, lean_object* v_m_1182_, lean_object* v_inst_1183_, lean_object* v_inst_1184_, lean_object* v_inst_1185_, lean_object* v_argIdx_1186_, lean_object* v_x_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_withNaryArg___redArg(v_inst_1183_, v_inst_1184_, v_inst_1185_, v_argIdx_1186_, v_x_1187_);
return v___x_1188_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0(void){
_start:
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1189_ = l_Lean_SubExpr_Pos_maxChildren;
v___x_1190_ = lean_unsigned_to_nat(2u);
v___x_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
lean_ctor_set(v___x_1191_, 1, v___x_1189_);
return v___x_1191_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default(void){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = lean_obj_once(&l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0, &l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0_once, _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default___closed__0);
return v___x_1192_;
}
}
static lean_object* _init_l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator(void){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_instInhabitedHoleIterator_default;
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos(lean_object* v_iter_1194_){
_start:
{
lean_object* v_curr_1195_; 
v_curr_1195_ = lean_ctor_get(v_iter_1194_, 0);
lean_inc(v_curr_1195_);
return v_curr_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos___boxed(lean_object* v_iter_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_toPos(v_iter_1196_);
lean_dec_ref(v_iter_1196_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_next(lean_object* v_iter_1198_){
_start:
{
lean_object* v_curr_1199_; lean_object* v_top_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1217_; 
v_curr_1199_ = lean_ctor_get(v_iter_1198_, 0);
v_top_1200_ = lean_ctor_get(v_iter_1198_, 1);
v_isSharedCheck_1217_ = !lean_is_exclusive(v_iter_1198_);
if (v_isSharedCheck_1217_ == 0)
{
v___x_1202_ = v_iter_1198_;
v_isShared_1203_ = v_isSharedCheck_1217_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_top_1200_);
lean_inc(v_curr_1199_);
lean_dec(v_iter_1198_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1217_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v___x_1204_ = lean_unsigned_to_nat(1u);
v___x_1205_ = lean_nat_add(v_curr_1199_, v___x_1204_);
lean_dec(v_curr_1199_);
v___x_1206_ = lean_nat_dec_eq(v___x_1205_, v_top_1200_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1208_; 
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 0, v___x_1205_);
v___x_1208_ = v___x_1202_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v___x_1205_);
lean_ctor_set(v_reuseFailAlloc_1209_, 1, v_top_1200_);
v___x_1208_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
return v___x_1208_;
}
}
else
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1215_; 
lean_dec(v___x_1205_);
v___x_1210_ = lean_unsigned_to_nat(2u);
v___x_1211_ = lean_nat_mul(v___x_1210_, v_top_1200_);
v___x_1212_ = l_Lean_SubExpr_Pos_maxChildren;
v___x_1213_ = lean_nat_mul(v___x_1212_, v_top_1200_);
lean_dec(v_top_1200_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 1, v___x_1213_);
lean_ctor_set(v___x_1202_, 0, v___x_1211_);
v___x_1215_ = v___x_1202_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v___x_1211_);
lean_ctor_set(v_reuseFailAlloc_1216_, 1, v___x_1213_);
v___x_1215_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
return v___x_1215_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__0(lean_object* v_s_1218_){
_start:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1219_ = lean_box(0);
v___x_1220_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_HoleIterator_next(v_s_1218_);
v___x_1221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1219_);
lean_ctor_set(v___x_1221_, 1, v___x_1220_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__1(lean_object* v_toPure_1222_, lean_object* v_curr_1223_, lean_object* v_____r_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = lean_apply_2(v_toPure_1222_, lean_box(0), v_curr_1223_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__2(lean_object* v_toPure_1226_, lean_object* v_modifyGet_1227_, lean_object* v___f_1228_, lean_object* v_toBind_1229_, lean_object* v_iter_1230_){
_start:
{
lean_object* v_curr_1231_; lean_object* v___f_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v_curr_1231_ = lean_ctor_get(v_iter_1230_, 0);
lean_inc(v_curr_1231_);
lean_dec_ref(v_iter_1230_);
v___f_1232_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1232_, 0, v_toPure_1226_);
lean_closure_set(v___f_1232_, 1, v_curr_1231_);
v___x_1233_ = lean_apply_2(v_modifyGet_1227_, lean_box(0), v___f_1228_);
v___x_1234_ = lean_apply_4(v_toBind_1229_, lean_box(0), lean_box(0), v___x_1233_, v___f_1232_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg(lean_object* v_inst_1236_, lean_object* v_inst_1237_){
_start:
{
lean_object* v_toApplicative_1238_; lean_object* v_toBind_1239_; lean_object* v_get_1240_; lean_object* v_modifyGet_1241_; lean_object* v_toPure_1242_; lean_object* v___f_1243_; lean_object* v___f_1244_; lean_object* v___x_1245_; 
v_toApplicative_1238_ = lean_ctor_get(v_inst_1236_, 0);
lean_inc_ref(v_toApplicative_1238_);
v_toBind_1239_ = lean_ctor_get(v_inst_1236_, 1);
lean_inc_n(v_toBind_1239_, 2);
lean_dec_ref(v_inst_1236_);
v_get_1240_ = lean_ctor_get(v_inst_1237_, 0);
lean_inc(v_get_1240_);
v_modifyGet_1241_ = lean_ctor_get(v_inst_1237_, 2);
lean_inc(v_modifyGet_1241_);
lean_dec_ref(v_inst_1237_);
v_toPure_1242_ = lean_ctor_get(v_toApplicative_1238_, 1);
lean_inc(v_toPure_1242_);
lean_dec_ref(v_toApplicative_1238_);
v___f_1243_ = ((lean_object*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___closed__0));
v___f_1244_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1244_, 0, v_toPure_1242_);
lean_closure_set(v___f_1244_, 1, v_modifyGet_1241_);
lean_closure_set(v___f_1244_, 2, v___f_1243_);
lean_closure_set(v___f_1244_, 3, v_toBind_1239_);
v___x_1245_ = lean_apply_4(v_toBind_1239_, lean_box(0), lean_box(0), v_get_1240_, v___f_1244_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos(lean_object* v_m_1246_, lean_object* v_inst_1247_, lean_object* v_inst_1248_){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Lean_PrettyPrinter_Delaborator_SubExpr_nextExtraPos___redArg(v_inst_1247_, v_inst_1248_);
return v___x_1249_;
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
