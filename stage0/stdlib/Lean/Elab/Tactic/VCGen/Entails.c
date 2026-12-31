// Lean compiler output
// Module: Lean.Elab.Tactic.VCGen.Entails
// Imports: public import Lean.Elab.Tactic.VCGen.Context public import Lean.Elab.Tactic.VCGen.RuleCache public import Lean.Elab.Tactic.VCGen.Util public import Lean.Meta.Sym.Util public import Lean.Meta.Tactic.Replace public import Std.WP import Lean.Meta.Sym.InferType import Lean.Meta.Sym.InstantiateMVarsS import Lean.Meta.Sym.AbstractS import Lean.Meta.Sym.MaxFVar import Lean.Meta.Sym.InstantiateS import Init.Sym.Lemmas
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
uint8_t l_Lean_Expr_isForall(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEqFast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
extern lean_object* l_Lean_Elab_Tactic_VCGen_latticeOps;
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_mkLatticeOpRuleCached___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_decLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Failed to unfold the Triple target of "};
static const lean_object* l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_unfoldTriple(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_unfoldTriple___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_fvarEq_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_introPre___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Failed to apply precondition intro rule to "};
static const lean_object* l_Lean_Elab_Tactic_VCGen_introPre___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_introPre___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_introPre___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_introPre___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introPre(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introPre___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "PreservesSup"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "upperAdjoint"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(184, 207, 242, 99, 37, 43, 114, 21)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(196, 52, 128, 160, 100, 147, 237, 166)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meet"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(194, 193, 63, 6, 53, 61, 199, 176)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "himp"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(173, 29, 48, 122, 5, 158, 45, 140)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8_value;
static const lean_array_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__9_value;
static const lean_array_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_splitForallLe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_splitForallLe_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "instCompleteLatticePi"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 67, 57, 247, 147, 127, 99, 32)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrFun"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(63, 110, 174, 29, 249, 91, 125, 152)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 153, 146, 175, 179, 220, 230, 134)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__6;
static lean_once_cell_t l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__7;
static const lean_closure_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__8_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__9_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__10_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__11_value;
static const lean_string_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "top_apply"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(230, 219, 32, 190, 96, 78, 240, 61)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "top"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 33, 148, 124, 218, 91, 248, 169)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "CompleteLattice"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ofProp_apply"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 140, 127, 117, 148, 144, 166, 107)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(43, 0, 38, 134, 51, 116, 27, 243)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofProp"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 140, 127, 117, 148, 144, 166, 107)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 160, 150, 32, 134, 96, 114, 42)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 37, .m_data = "Failed to strip the `⊤ ⊑` wrapper of "};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "PartialOrder"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rel"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(179, 3, 218, 237, 219, 72, 94, 177)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(41, 174, 7, 105, 99, 77, 97, 125)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elimTopPre(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
uint32_t v_idx_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v_idx_7_ = 0;
v_env_8_ = lean_st_ref_get_field(v___y_5_, v_idx_7_);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__0));
v___x_46_ = l_Lean_stringToMessageData(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_unfoldTriple(lean_object* v_goal_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v___y_61_; lean_object* v___y_62_; lean_object* v___y_63_; lean_object* v___y_64_; lean_object* v___y_65_; lean_object* v___y_66_; lean_object* v___y_67_; lean_object* v___y_68_; lean_object* v___y_69_; lean_object* v___y_70_; lean_object* v___y_71_; lean_object* v_backwardRules_77_; lean_object* v_tripleIntro_78_; lean_object* v___x_79_; lean_object* v___y_80_; uint8_t v___y_81_; 
v_backwardRules_77_ = lean_ctor_get(v_a_48_, 0);
v_tripleIntro_78_ = lean_ctor_get(v_backwardRules_77_, 0);
v___x_79_ = lean_box(0);
lean_inc(v_goal_47_);
lean_inc_ref(v_tripleIntro_78_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v_tripleIntro_78_, v_goal_47_, v___x_79_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_);
v___y_80_ = _res.v0;
v___y_81_ = _res.v1;
}
if (v___y_81_ == 0)
{
if (lean_obj_tag(v___y_80_) == 1)
{
lean_object* v_mvarIds_82_; 
v_mvarIds_82_ = lean_ctor_get(v___y_80_, 0);
lean_inc(v_mvarIds_82_);
lean_dec_ref_known(v___y_80_, 1);
if (lean_obj_tag(v_mvarIds_82_) == 1)
{
lean_object* v_tail_83_; 
v_tail_83_ = lean_ctor_get(v_mvarIds_82_, 1);
if (lean_obj_tag(v_tail_83_) == 0)
{
lean_object* v_head_84_; uint8_t v_tag_85_; 
lean_dec(v_goal_47_);
v_head_84_ = lean_ctor_get(v_mvarIds_82_, 0);
lean_inc(v_head_84_);
lean_dec_ref_known(v_mvarIds_82_, 2);
v_tag_85_ = 0;
struct lean_results_1 _res = {v_head_84_, v_tag_85_};
return _res;
}
else
{
lean_dec_ref_known(v_mvarIds_82_, 2);
v___y_61_ = v_a_48_;
v___y_62_ = v_a_49_;
v___y_63_ = v_a_50_;
v___y_64_ = v_a_51_;
v___y_65_ = v_a_52_;
v___y_66_ = v_a_53_;
v___y_67_ = v_a_54_;
v___y_68_ = v_a_55_;
v___y_69_ = v_a_56_;
v___y_70_ = v_a_57_;
v___y_71_ = v_a_58_;
goto v___jp_60_;
}
}
else
{
lean_dec(v_mvarIds_82_);
v___y_61_ = v_a_48_;
v___y_62_ = v_a_49_;
v___y_63_ = v_a_50_;
v___y_64_ = v_a_51_;
v___y_65_ = v_a_52_;
v___y_66_ = v_a_53_;
v___y_67_ = v_a_54_;
v___y_68_ = v_a_55_;
v___y_69_ = v_a_56_;
v___y_70_ = v_a_57_;
v___y_71_ = v_a_58_;
goto v___jp_60_;
}
}
else
{
lean_dec(v___y_80_);
v___y_61_ = v_a_48_;
v___y_62_ = v_a_49_;
v___y_63_ = v_a_50_;
v___y_64_ = v_a_51_;
v___y_65_ = v_a_52_;
v___y_66_ = v_a_53_;
v___y_67_ = v_a_54_;
v___y_68_ = v_a_55_;
v___y_69_ = v_a_56_;
v___y_70_ = v_a_57_;
v___y_71_ = v_a_58_;
goto v___jp_60_;
}
}
else
{
uint8_t v_tag_86_; 
lean_dec(v_goal_47_);
v_tag_86_ = 1;
struct lean_results_1 _res = {v___y_80_, v_tag_86_};
return _res;
}
v___jp_60_:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__1, &l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_unfoldTriple___closed__1);
v___x_73_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_73_, 0, v_goal_47_);
v___x_74_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_72_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(v___x_74_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_unfoldTriple___boxed(lean_object* v_goal_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_unfoldTriple(v_goal_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec(v_a_92_);
lean_dec_ref(v_a_91_);
lean_dec(v_a_90_);
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0(lean_object* v_00_u03b1_101_, lean_object* v_msg_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(v_msg_102_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___boxed(lean_object* v_00_u03b1_117_, lean_object* v_msg_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0(v_00_u03b1_117_, v_msg_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec(v___y_121_);
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_fvarEq_x3f(lean_object* v_00_u03c6_135_){
_start:
{
lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_136_ = l_Lean_Expr_cleanupAnnotations(v_00_u03c6_135_);
v___x_137_ = l_Lean_Expr_isApp(v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; 
lean_dec_ref(v___x_136_);
v___x_138_ = lean_box(0);
return v___x_138_;
}
else
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = l_Lean_Expr_appFnCleanup___redArg(v___x_136_);
v___x_140_ = l_Lean_Expr_isApp(v___x_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; 
lean_dec_ref(v___x_139_);
lean_dec_ref(v___x_136_);
v___x_141_ = lean_box(0);
return v___x_141_;
}
else
{
lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = l_Lean_Expr_appFnCleanup___redArg(v___x_139_);
v___x_143_ = l_Lean_Expr_isApp(v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; 
lean_dec_ref(v___x_142_);
lean_dec_ref(v___x_139_);
lean_dec_ref(v___x_136_);
v___x_144_ = lean_box(0);
return v___x_144_;
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_145_ = l_Lean_Expr_appFnCleanup___redArg(v___x_142_);
lean_dec_ref(v___x_142_);
v___x_146_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__1));
v___x_147_ = l_Lean_Expr_isConstOf(v___x_145_, v___x_146_);
lean_dec_ref(v___x_145_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; 
lean_dec_ref(v___x_139_);
lean_dec_ref(v___x_136_);
v___x_148_ = lean_box(0);
return v___x_148_;
}
else
{
lean_object* v_arg_149_; 
v_arg_149_ = lean_ctor_get(v___x_139_, 1);
lean_inc_ref(v_arg_149_);
lean_dec_ref(v___x_139_);
if (lean_ptr_tag(v_arg_149_) == 1)
{
lean_object* v_fvarId_150_; lean_object* v_arg_151_; uint8_t v___x_152_; 
v_fvarId_150_ = lean_ctor_get(v_arg_149_, 0);
lean_inc_n(v_fvarId_150_, 2);
lean_dec_ref_known(v_arg_149_, 1);
v_arg_151_ = lean_ctor_get(v___x_136_, 1);
lean_inc_ref(v_arg_151_);
lean_dec_ref(v___x_136_);
v___x_152_ = l_Lean_Expr_containsFVar(v_arg_151_, v_fvarId_150_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_153_, 0, v_fvarId_150_);
lean_ctor_set(v___x_153_, 1, v_arg_151_);
v___x_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
return v___x_154_;
}
else
{
lean_object* v___x_155_; 
lean_dec_ref(v_arg_151_);
lean_dec(v_fvarId_150_);
v___x_155_ = lean_box(0);
return v___x_155_;
}
}
else
{
lean_object* v___x_156_; 
lean_dec_ref(v_arg_149_);
lean_dec_ref(v___x_136_);
v___x_156_ = lean_box(0);
return v___x_156_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___boxed(lean_object* v_00_u03c6_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Lean_Elab_Tactic_VCGen_fvarEq_x3f(v_00_u03c6_157_);
lean_dec_ref(v_00_u03c6_157_);
return v_res_158_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_introPre___closed__1(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_160_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_introPre___closed__0));
v___x_161_ = l_Lean_stringToMessageData(v___x_160_);
return v___x_161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_introPre(lean_object* v_rule_162_, lean_object* v_goal_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v___y_177_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v___y_180_; lean_object* v___x_186_; lean_object* v___y_187_; uint8_t v___y_188_; 
v___x_186_ = lean_box(0);
lean_inc(v_goal_163_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v_rule_162_, v_goal_163_, v___x_186_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_);
v___y_187_ = _res.v0;
v___y_188_ = _res.v1;
}
if (v___y_188_ == 0)
{
if (lean_obj_tag(v___y_187_) == 1)
{
lean_object* v_mvarIds_189_; 
v_mvarIds_189_ = lean_ctor_get(v___y_187_, 0);
lean_inc(v_mvarIds_189_);
lean_dec_ref_known(v___y_187_, 1);
if (lean_obj_tag(v_mvarIds_189_) == 1)
{
lean_object* v_tail_190_; 
v_tail_190_ = lean_ctor_get(v_mvarIds_189_, 1);
if (lean_obj_tag(v_tail_190_) == 0)
{
lean_object* v_head_191_; uint8_t v_tag_192_; 
lean_dec(v_goal_163_);
v_head_191_ = lean_ctor_get(v_mvarIds_189_, 0);
lean_inc(v_head_191_);
lean_dec_ref_known(v_mvarIds_189_, 2);
v_tag_192_ = 0;
struct lean_results_1 _res = {v_head_191_, v_tag_192_};
return _res;
}
else
{
lean_dec_ref_known(v_mvarIds_189_, 2);
v___y_177_ = v_a_171_;
v___y_178_ = v_a_172_;
v___y_179_ = v_a_173_;
v___y_180_ = v_a_174_;
goto v___jp_176_;
}
}
else
{
lean_dec(v_mvarIds_189_);
v___y_177_ = v_a_171_;
v___y_178_ = v_a_172_;
v___y_179_ = v_a_173_;
v___y_180_ = v_a_174_;
goto v___jp_176_;
}
}
else
{
lean_dec(v___y_187_);
v___y_177_ = v_a_171_;
v___y_178_ = v_a_172_;
v___y_179_ = v_a_173_;
v___y_180_ = v_a_174_;
goto v___jp_176_;
}
}
else
{
uint8_t v_tag_193_; 
lean_dec(v_goal_163_);
v_tag_193_ = 1;
struct lean_results_1 _res = {v___y_187_, v_tag_193_};
return _res;
}
v___jp_176_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_181_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_introPre___closed__1, &l_Lean_Elab_Tactic_VCGen_introPre___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_introPre___closed__1);
v___x_182_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_182_, 0, v_goal_163_);
v___x_183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_183_, 0, v___x_181_);
lean_ctor_set(v___x_183_, 1, v___x_182_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(v___x_183_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_introPre___boxed(lean_object* v_rule_194_, lean_object* v_goal_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_introPre(v_rule_194_, v_goal_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
return v_res_208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg(lean_object* v_declName_209_, lean_object* v_us_210_, lean_object* v___y_211_){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Lean_Expr_const___override(v_declName_209_, v_us_210_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_213_, v___y_211_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg___boxed(lean_object* v_declName_216_, lean_object* v_us_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_res_220_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg(v_declName_216_, v_us_217_, v___y_218_);
v_res_220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_220_, 0, _res.v0);
}
lean_dec(v___y_218_);
return v_res_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0(lean_object* v_declName_221_, lean_object* v_us_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg(v_declName_221_, v_us_222_, v___y_229_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___boxed(lean_object* v_declName_237_, lean_object* v_us_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0(v_declName_237_, v_us_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
return v_res_251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg(lean_object* v_f_252_, lean_object* v_a_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v___y_262_; lean_object* v___x_266_; uint8_t v_debug_267_; 
v___x_266_ = lean_st_ref_get(v___y_255_);
v_debug_267_ = lean_ctor_get_uint8(v___x_266_, sizeof(void*)*13);
lean_dec(v___x_266_);
if (v_debug_267_ == 0)
{
v___y_262_ = v___y_255_;
goto v___jp_261_;
}
else
{
lean_object* v___y_268_; uint8_t v___y_269_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_252_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_object* v___y_270_; uint8_t v___y_271_; 
lean_dec(v___y_268_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
if (v___y_271_ == 0)
{
lean_dec(v___y_270_);
v___y_262_ = v___y_255_;
goto v___jp_261_;
}
else
{
uint8_t v_tag_272_; 
lean_dec_ref(v_a_253_);
lean_dec_ref(v_f_252_);
v_tag_272_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_272_};
return _res;
}
}
else
{
uint8_t v_tag_273_; 
lean_dec_ref(v_a_253_);
lean_dec_ref(v_f_252_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_273_};
return _res;
}
}
v___jp_261_:
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_Expr_app___override(v_f_252_, v_a_253_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_263_, v___y_262_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_f_274_, lean_object* v_a_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v_res_283_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg(v_f_274_, v_a_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec(v___y_277_);
lean_dec_ref(v___y_276_);
return v_res_283_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1(lean_object* v_args_284_, lean_object* v_endIdx_285_, lean_object* v_b_286_, lean_object* v_i_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_){
_start:
{
uint8_t v___x_300_; 
v___x_300_ = lean_nat_dec_le(v_endIdx_285_, v_i_287_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___y_303_; uint8_t v___y_304_; 
v___x_301_ = l_Lean_instInhabitedExpr;
v___x_302_ = lean_array_get_borrowed(v___x_301_, v_args_284_, v_i_287_);
lean_inc(v___x_302_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg(v_b_286_, v___x_302_, v___y_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = lean_unsigned_to_nat(1u);
v___x_306_ = lean_nat_add(v_i_287_, v___x_305_);
lean_dec(v_i_287_);
v_b_286_ = v___y_303_;
v_i_287_ = v___x_306_;
goto _start;
}
else
{
lean_dec(v_i_287_);
struct lean_results_1 _res = {v___y_303_, v___y_304_};
return _res;
}
}
else
{
uint8_t v_tag_309_; 
lean_dec(v_i_287_);
v_tag_309_ = 0;
struct lean_results_1 _res = {v_b_286_, v_tag_309_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1___boxed(lean_object* v_args_310_, lean_object* v_endIdx_311_, lean_object* v_b_312_, lean_object* v_i_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1(v_args_310_, v_endIdx_311_, v_b_312_, v_i_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
lean_dec(v___y_316_);
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
lean_dec(v_endIdx_311_);
lean_dec_ref(v_args_310_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1(lean_object* v_f_327_, lean_object* v_args_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_array_get_size(v_args_328_);
return l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1(v_args_328_, v___x_342_, v_f_327_, v___x_341_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1___boxed(lean_object* v_f_345_, lean_object* v_args_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v_res_359_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1(v_f_345_, v_args_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_);
v_res_359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_359_, 0, _res.v0);
}
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec_ref(v_args_346_);
return v_res_359_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f(lean_object* v_goal_383_, lean_object* v_rhs_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v___y_408_; lean_object* v___y_409_; lean_object* v___y_410_; lean_object* v___y_411_; lean_object* v___x_423_; lean_object* v_head_425_; lean_object* v_args_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_423_ = l_Lean_instInhabitedExpr;
v___x_490_ = l_Lean_Expr_getAppFn(v_rhs_384_);
v___x_491_ = l_Lean_Expr_isApp(v_rhs_384_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; 
v___x_492_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v_head_425_ = v___x_490_;
v_args_426_ = v___x_492_;
v___y_427_ = v_a_385_;
v___y_428_ = v_a_386_;
v___y_429_ = v_a_387_;
v___y_430_ = v_a_388_;
v___y_431_ = v_a_389_;
v___y_432_ = v_a_390_;
v___y_433_ = v_a_391_;
v___y_434_ = v_a_392_;
v___y_435_ = v_a_393_;
v___y_436_ = v_a_394_;
v___y_437_ = v_a_395_;
goto v___jp_424_;
}
else
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = l_Lean_Expr_getAppNumArgs(v_rhs_384_);
v___x_494_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_493_, v_rhs_384_);
lean_dec(v___x_493_);
v_head_425_ = v___x_490_;
v_args_426_ = v___x_494_;
v___y_427_ = v_a_385_;
v___y_428_ = v_a_386_;
v___y_429_ = v_a_387_;
v___y_430_ = v_a_388_;
v___y_431_ = v_a_389_;
v___y_432_ = v_a_390_;
v___y_433_ = v_a_391_;
v___y_434_ = v_a_392_;
v___y_435_ = v_a_393_;
v___y_436_ = v_a_394_;
v___y_437_ = v_a_395_;
goto v___jp_424_;
}
v___jp_397_:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___y_414_; uint8_t v___y_415_; 
v___x_412_ = lean_unsigned_to_nat(3u);
lean_inc_ref(v___y_408_);
v___x_413_ = lean_array_set(v___y_411_, v___x_412_, v___y_408_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1(v___y_399_, v___x_413_, v___y_398_, v___y_407_, v___y_401_, v___y_400_, v___y_405_, v___y_402_, v___y_406_, v___y_410_, v___y_409_, v___y_403_, v___y_404_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
lean_dec_ref(v___x_413_);
if (v___y_415_ == 0)
{
lean_object* v___y_416_; uint8_t v___y_417_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEqFast(v_goal_383_, v___y_414_, v___y_410_, v___y_409_, v___y_403_, v___y_404_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v_tag_420_; 
v___x_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_418_, 0, v___y_416_);
lean_ctor_set(v___x_418_, 1, v___y_408_);
v___x_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
v_tag_420_ = 0;
struct lean_results_1 _res = {v___x_419_, v_tag_420_};
return _res;
}
else
{
uint8_t v_tag_421_; 
lean_dec_ref(v___y_408_);
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_416_, v_tag_421_};
return _res;
}
}
else
{
uint8_t v_tag_422_; 
lean_dec_ref(v___y_408_);
lean_dec(v_goal_383_);
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_414_, v_tag_422_};
return _res;
}
}
v___jp_424_:
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__4));
v___x_439_ = l_Lean_Expr_isConstOf(v_head_425_, v___x_438_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; uint8_t v_tag_441_; 
lean_dec_ref(v_args_426_);
lean_dec_ref(v_head_425_);
lean_dec(v_goal_383_);
v___x_440_ = lean_box(0);
v_tag_441_ = 0;
struct lean_results_1 _res = {v___x_440_, v_tag_441_};
return _res;
}
else
{
lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_442_ = lean_unsigned_to_nat(4u);
v___x_443_ = lean_array_get_size(v_args_426_);
v___x_444_ = lean_nat_dec_lt(v___x_442_, v___x_443_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; uint8_t v_tag_446_; 
lean_dec_ref(v_args_426_);
lean_dec_ref(v_head_425_);
lean_dec(v_goal_383_);
v___x_445_ = lean_box(0);
v_tag_446_ = 0;
struct lean_results_1 _res = {v___x_445_, v_tag_446_};
return _res;
}
else
{
lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_447_ = lean_array_fget_borrowed(v_args_426_, v___x_442_);
v___x_448_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__6));
v___x_449_ = l_Lean_Expr_isAppOf(v___x_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; uint8_t v_tag_451_; 
lean_dec_ref(v_args_426_);
lean_dec_ref(v_head_425_);
lean_dec(v_goal_383_);
v___x_450_ = lean_box(0);
v_tag_451_ = 0;
struct lean_results_1 _res = {v___x_450_, v_tag_451_};
return _res;
}
else
{
lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_452_ = lean_unsigned_to_nat(5u);
v___x_453_ = lean_nat_dec_lt(v___x_452_, v___x_443_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; uint8_t v_tag_455_; 
lean_dec_ref(v_args_426_);
lean_dec_ref(v_head_425_);
lean_dec(v_goal_383_);
v___x_454_ = lean_box(0);
v_tag_455_ = 0;
struct lean_results_1 _res = {v___x_454_, v_tag_455_};
return _res;
}
else
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___y_463_; uint8_t v___y_464_; 
v___x_456_ = lean_array_fget_borrowed(v_args_426_, v___x_452_);
v___x_457_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__8));
v___x_458_ = lean_unsigned_to_nat(1u);
v___x_459_ = l_Lean_Expr_constLevels_x21(v_head_425_);
lean_dec_ref(v_head_425_);
v___x_460_ = lean_unsigned_to_nat(0u);
v___x_461_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__9));
lean_inc(v___x_459_);
v___x_462_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v___x_459_, v___x_459_, v___x_458_, v___x_461_);
lean_dec(v___x_459_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__0___redArg(v___x_457_, v___x_462_, v___y_433_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
if (v___y_464_ == 0)
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___y_474_; uint8_t v___y_475_; 
v___x_465_ = lean_array_get_borrowed(v___x_423_, v_args_426_, v___x_460_);
v___x_466_ = lean_unsigned_to_nat(2u);
v___x_467_ = lean_array_get_borrowed(v___x_423_, v_args_426_, v___x_466_);
v___x_468_ = l_Lean_Expr_appArg_x21(v___x_447_);
v___x_469_ = lean_mk_empty_array_with_capacity(v___x_442_);
lean_inc(v___x_465_);
v___x_470_ = lean_array_push(v___x_469_, v___x_465_);
lean_inc(v___x_467_);
v___x_471_ = lean_array_push(v___x_470_, v___x_467_);
v___x_472_ = lean_array_push(v___x_471_, v___x_468_);
lean_inc(v___x_456_);
v___x_473_ = lean_array_push(v___x_472_, v___x_456_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1(v___y_463_, v___x_473_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
lean_dec_ref(v___x_473_);
if (v___y_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___y_478_; uint8_t v___y_479_; 
v___x_476_ = lean_unsigned_to_nat(6u);
v___x_477_ = l_Array_extract___redArg(v_args_426_, v___x_476_, v___x_443_);
lean_dec_ref(v_args_426_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1(v___y_474_, v___x_477_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v___y_478_ = _res.v0;
v___y_479_ = _res.v1;
}
lean_dec_ref(v___x_477_);
if (v___y_479_ == 0)
{
lean_object* v___y_480_; uint8_t v___y_481_; 
lean_inc(v_goal_383_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_383_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
if (v___y_481_ == 0)
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = l_Lean_Expr_getAppFn(v___y_480_);
v___x_483_ = l_Lean_Expr_isApp(v___y_480_);
if (v___x_483_ == 0)
{
lean_dec(v___y_480_);
v___y_398_ = v___y_427_;
v___y_399_ = v___x_482_;
v___y_400_ = v___y_430_;
v___y_401_ = v___y_429_;
v___y_402_ = v___y_432_;
v___y_403_ = v___y_436_;
v___y_404_ = v___y_437_;
v___y_405_ = v___y_431_;
v___y_406_ = v___y_433_;
v___y_407_ = v___y_428_;
v___y_408_ = v___y_478_;
v___y_409_ = v___y_435_;
v___y_410_ = v___y_434_;
v___y_411_ = v___x_461_;
goto v___jp_397_;
}
else
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = l_Lean_Expr_getAppNumArgs(v___y_480_);
v___x_485_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_484_, v___y_480_);
lean_dec(v___y_480_);
lean_dec(v___x_484_);
v___y_398_ = v___y_427_;
v___y_399_ = v___x_482_;
v___y_400_ = v___y_430_;
v___y_401_ = v___y_429_;
v___y_402_ = v___y_432_;
v___y_403_ = v___y_436_;
v___y_404_ = v___y_437_;
v___y_405_ = v___y_431_;
v___y_406_ = v___y_433_;
v___y_407_ = v___y_428_;
v___y_408_ = v___y_478_;
v___y_409_ = v___y_435_;
v___y_410_ = v___y_434_;
v___y_411_ = v___x_485_;
goto v___jp_397_;
}
}
else
{
uint8_t v_tag_486_; 
lean_dec(v___y_478_);
lean_dec(v_goal_383_);
v_tag_486_ = 1;
struct lean_results_1 _res = {v___y_480_, v_tag_486_};
return _res;
}
}
else
{
uint8_t v_tag_487_; 
lean_dec(v_goal_383_);
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_478_, v_tag_487_};
return _res;
}
}
else
{
uint8_t v_tag_488_; 
lean_dec_ref(v_args_426_);
lean_dec(v_goal_383_);
v_tag_488_ = 1;
struct lean_results_1 _res = {v___y_474_, v_tag_488_};
return _res;
}
}
else
{
uint8_t v_tag_489_; 
lean_dec_ref(v_args_426_);
lean_dec(v_goal_383_);
v_tag_489_ = 1;
struct lean_results_1 _res = {v___y_463_, v_tag_489_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___boxed(lean_object* v_goal_495_, lean_object* v_rhs_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f(v_goal_495_, v_rhs_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
lean_dec(v_a_507_);
lean_dec_ref(v_a_506_);
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
lean_dec(v_a_499_);
lean_dec(v_a_498_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_rhs_496_);
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2(lean_object* v_f_510_, lean_object* v_a_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___redArg(v_f_510_, v_a_511_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_, v___y_522_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_f_526_, lean_object* v_a_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v_res_540_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f_spec__1_spec__1_spec__2(v_f_526_, v_a_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg(lean_object* v_a_541_, lean_object* v_x_542_){
_start:
{
if (!lean_is_scalar(v_x_542_))
{
lean_object* v_key_544_; lean_object* v_value_545_; lean_object* v_tail_546_; uint8_t v___x_547_; 
v_key_544_ = lean_ctor_get(v_x_542_, 0);
v_value_545_ = lean_ctor_get(v_x_542_, 1);
v_tail_546_ = lean_ctor_get(v_x_542_, 2);
v___x_547_ = lean_name_eq(v_key_544_, v_a_541_);
if (v___x_547_ == 0)
{
v_x_542_ = v_tail_546_;
goto _start;
}
else
{
lean_object* v___x_549_; 
lean_inc(v_value_545_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v_value_545_);
return v___x_549_;
}
}
else
{
lean_object* v___x_543_; 
v___x_543_ = lean_box(0);
return v___x_543_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg(v_a_550_, v_x_551_);
lean_dec(v_x_551_);
lean_dec(v_a_550_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg(lean_object* v_m_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_buckets_555_; lean_object* v___x_556_; uint64_t v___y_558_; 
v_buckets_555_ = lean_ctor_get(v_m_553_, 1);
v___x_556_ = lean_array_get_size(v_buckets_555_);
if (lean_obj_tag(v_a_554_) == 0)
{
uint64_t v___x_572_; 
v___x_572_ = 1723ULL;
v___y_558_ = v___x_572_;
goto v___jp_557_;
}
else
{
uint64_t v_hash_573_; 
v_hash_573_ = lean_ctor_get_uint64(v_a_554_, sizeof(void*)*2);
v___y_558_ = v_hash_573_;
goto v___jp_557_;
}
v___jp_557_:
{
uint64_t v___x_559_; uint64_t v___x_560_; uint64_t v_fold_561_; uint64_t v___x_562_; uint64_t v___x_563_; uint64_t v___x_564_; size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_559_ = 32ULL;
v___x_560_ = lean_uint64_shift_right(v___y_558_, v___x_559_);
v_fold_561_ = lean_uint64_xor(v___y_558_, v___x_560_);
v___x_562_ = 16ULL;
v___x_563_ = lean_uint64_shift_right(v_fold_561_, v___x_562_);
v___x_564_ = lean_uint64_xor(v_fold_561_, v___x_563_);
v___x_565_ = lean_uint64_to_usize(v___x_564_);
v___x_566_ = lean_usize_of_nat(v___x_556_);
v___x_567_ = ((size_t)1ULL);
v___x_568_ = lean_usize_sub(v___x_566_, v___x_567_);
v___x_569_ = lean_usize_land(v___x_565_, v___x_568_);
v___x_570_ = lean_array_uget_borrowed(v_buckets_555_, v___x_569_);
v___x_571_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg(v_a_554_, v___x_570_);
return v___x_571_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg___boxed(lean_object* v_m_574_, lean_object* v_a_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg(v_m_574_, v_a_575_);
lean_dec(v_a_575_);
lean_dec_ref(v_m_574_);
return v_res_576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f(lean_object* v_goal_577_, lean_object* v_rhs_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v___y_591_; uint8_t v___y_592_; 
lean_inc(v_goal_577_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f(v_goal_577_, v_rhs_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
if (v___y_592_ == 0)
{
lean_object* v_fst_594_; lean_object* v_snd_595_; 
if (!lean_is_scalar(v___y_591_))
{
lean_object* v_val_628_; lean_object* v_fst_629_; lean_object* v_snd_630_; 
lean_dec_ref(v_rhs_578_);
lean_dec(v_goal_577_);
v_val_628_ = lean_ctor_get(v___y_591_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v___y_591_, 1);
v_fst_629_ = lean_ctor_get(v_val_628_, 0);
lean_inc(v_fst_629_);
v_snd_630_ = lean_ctor_get(v_val_628_, 1);
lean_inc(v_snd_630_);
lean_dec(v_val_628_);
v_fst_594_ = v_fst_629_;
v_snd_595_ = v_snd_630_;
goto v___jp_593_;
}
else
{
v_fst_594_ = v_goal_577_;
v_snd_595_ = v_rhs_578_;
goto v___jp_593_;
}
v___jp_593_:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = l_Lean_Expr_getAppFn(v_snd_595_);
v___x_597_ = l_Lean_Expr_constName_x3f(v___x_596_);
lean_dec_ref(v___x_596_);
if (lean_obj_tag(v___x_597_) == 1)
{
lean_object* v_val_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_val_598_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_val_598_);
lean_dec_ref_known(v___x_597_, 1);
v___x_599_ = l_Lean_Elab_Tactic_VCGen_latticeOps;
v___x_600_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg(v___x_599_, v_val_598_);
lean_dec(v_val_598_);
if (lean_obj_tag(v___x_600_) == 1)
{
lean_object* v_val_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_623_; 
v_val_601_ = lean_ctor_get(v___x_600_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_600_);
if (v_isSharedCheck_623_ == 0)
{
v___x_603_ = v___x_600_;
v_isShared_604_ = v_isSharedCheck_623_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_val_601_);
lean_dec(v___x_600_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_623_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v_applies_x3f_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
v_applies_x3f_605_ = lean_ctor_get(v_val_601_, 4);
lean_inc_ref(v_applies_x3f_605_);
lean_inc_ref(v_snd_595_);
v___x_606_ = lean_apply_1(v_applies_x3f_605_, v_snd_595_);
v___x_607_ = lean_unbox(v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; uint8_t v_tag_609_; 
lean_del_object(v___x_603_);
lean_dec(v_val_601_);
lean_dec_ref(v_snd_595_);
lean_dec(v_fst_594_);
v___x_608_ = lean_box(0);
v_tag_609_ = 0;
struct lean_results_1 _res = {v___x_608_, v_tag_609_};
return _res;
}
else
{
lean_object* v___y_610_; uint8_t v___y_611_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_mkLatticeOpRuleCached___redArg(v_snd_595_, v_val_601_, v_a_580_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
lean_dec_ref(v_snd_595_);
if (v___y_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
v___x_612_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v___y_610_, v_fst_594_, v___x_612_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
if (!lean_is_scalar(v___y_613_))
{
lean_object* v_mvarIds_616_; lean_object* v___x_618_; 
v_mvarIds_616_ = lean_ctor_get(v___y_613_, 0);
lean_inc(v_mvarIds_616_);
lean_dec_ref_known(v___y_613_, 1);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v_mvarIds_616_);
v___x_618_ = v___x_603_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_mvarIds_616_);
v___x_618_ = v_reuseFailAlloc_620_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
uint8_t v_tag_619_; 
v_tag_619_ = 0;
struct lean_results_1 _res = {v___x_618_, v_tag_619_};
return _res;
}
}
else
{
uint8_t v_tag_615_; 
lean_del_object(v___x_603_);
v_tag_615_ = 0;
struct lean_results_1 _res = {v___x_612_, v_tag_615_};
return _res;
}
}
else
{
uint8_t v_tag_621_; 
lean_del_object(v___x_603_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_621_};
return _res;
}
}
else
{
uint8_t v_tag_622_; 
lean_del_object(v___x_603_);
lean_dec(v_fst_594_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_622_};
return _res;
}
}
}
}
else
{
lean_object* v___x_624_; uint8_t v_tag_625_; 
lean_dec(v___x_600_);
lean_dec_ref(v_snd_595_);
lean_dec(v_fst_594_);
v___x_624_ = lean_box(0);
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
}
else
{
lean_object* v___x_626_; uint8_t v_tag_627_; 
lean_dec(v___x_597_);
lean_dec_ref(v_snd_595_);
lean_dec(v_fst_594_);
v___x_626_ = lean_box(0);
v_tag_627_ = 0;
struct lean_results_1 _res = {v___x_626_, v_tag_627_};
return _res;
}
}
}
else
{
uint8_t v_tag_631_; 
lean_dec_ref(v_rhs_578_);
lean_dec(v_goal_577_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_591_, v_tag_631_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f___boxed(lean_object* v_goal_632_, lean_object* v_rhs_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_res_646_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f(v_goal_632_, v_rhs_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec(v_a_642_);
lean_dec_ref(v_a_641_);
lean_dec(v_a_640_);
lean_dec_ref(v_a_639_);
lean_dec(v_a_638_);
lean_dec_ref(v_a_637_);
lean_dec(v_a_636_);
lean_dec(v_a_635_);
lean_dec_ref(v_a_634_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0(lean_object* v_00_u03b2_647_, lean_object* v_m_648_, lean_object* v_a_649_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___redArg(v_m_648_, v_a_649_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0___boxed(lean_object* v_00_u03b2_651_, lean_object* v_m_652_, lean_object* v_a_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0(v_00_u03b2_651_, v_m_652_, v_a_653_);
lean_dec(v_a_653_);
lean_dec_ref(v_m_652_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0(lean_object* v_00_u03b2_655_, lean_object* v_a_656_, lean_object* v_x_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___redArg(v_a_656_, v_x_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_659_, lean_object* v_a_660_, lean_object* v_x_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_splitLatticeOp_x3f_spec__0_spec__0(v_00_u03b2_659_, v_a_660_, v_x_661_);
lean_dec(v_x_661_);
lean_dec(v_a_660_);
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_splitForallLe_x3f(lean_object* v_goal_663_, lean_object* v_rhs_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
uint8_t v___x_677_; 
v___x_677_ = l_Lean_Expr_isForall(v_rhs_664_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; uint8_t v_tag_679_; 
lean_dec(v_goal_663_);
v___x_678_ = lean_box(0);
v_tag_679_ = 0;
struct lean_results_1 _res = {v___x_678_, v_tag_679_};
return _res;
}
else
{
lean_object* v_backwardRules_680_; lean_object* v_forallIntro_681_; lean_object* v___x_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v_backwardRules_680_ = lean_ctor_get(v_a_665_, 0);
v_forallIntro_681_ = lean_ctor_get(v_backwardRules_680_, 11);
v___x_682_ = lean_box(0);
lean_inc_ref(v_forallIntro_681_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Lean_Meta_Sym_BackwardRule_applyChecked(v_forallIntro_681_, v_goal_663_, v___x_682_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
if (!lean_is_scalar(v___y_683_))
{
lean_object* v_mvarIds_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_694_; 
v_mvarIds_686_ = lean_ctor_get(v___y_683_, 0);
v_isSharedCheck_694_ = !lean_is_exclusive(v___y_683_);
if (v_isSharedCheck_694_ == 0)
{
v___x_688_ = v___y_683_;
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_mvarIds_686_);
lean_dec(v___y_683_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_691_; 
if (v_isShared_689_ == 0)
{
v___x_691_ = v___x_688_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_mvarIds_686_);
v___x_691_ = v_reuseFailAlloc_693_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
uint8_t v_tag_692_; 
v_tag_692_ = 0;
struct lean_results_1 _res = {v___x_691_, v_tag_692_};
return _res;
}
}
}
else
{
uint8_t v_tag_685_; 
v_tag_685_ = 0;
struct lean_results_1 _res = {v___x_682_, v_tag_685_};
return _res;
}
}
else
{
uint8_t v_tag_695_; 
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_695_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_splitForallLe_x3f___boxed(lean_object* v_goal_696_, lean_object* v_rhs_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_res_710_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_splitForallLe_x3f(v_goal_696_, v_rhs_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_);
v_res_710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_710_, 0, _res.v0);
}
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
lean_dec(v_a_706_);
lean_dec_ref(v_a_705_);
lean_dec(v_a_704_);
lean_dec_ref(v_a_703_);
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec(v_a_699_);
lean_dec_ref(v_a_698_);
lean_dec_ref(v_rhs_697_);
return v_res_710_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0(lean_object* v_pointwise_725_, lean_object* v___x_726_, lean_object* v___x_727_, lean_object* v___x_728_, lean_object* v_a_729_, lean_object* v_x_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v_snd_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_926_; 
v_snd_739_ = lean_ctor_get(v___y_731_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v___y_731_);
if (v_isSharedCheck_926_ == 0)
{
lean_object* v_unused_927_; 
v_unused_927_ = lean_ctor_get(v___y_731_, 0);
lean_dec(v_unused_927_);
v___x_741_ = v___y_731_;
v_isShared_742_ = v_isSharedCheck_926_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_snd_739_);
lean_dec(v___y_731_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_926_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v_snd_743_; lean_object* v_snd_744_; lean_object* v_snd_745_; lean_object* v_fst_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_924_; 
v_snd_743_ = lean_ctor_get(v_snd_739_, 1);
lean_inc(v_snd_743_);
v_snd_744_ = lean_ctor_get(v_snd_743_, 1);
lean_inc(v_snd_744_);
v_snd_745_ = lean_ctor_get(v_snd_744_, 1);
lean_inc(v_snd_745_);
v_fst_746_ = lean_ctor_get(v_snd_739_, 0);
v_isSharedCheck_924_ = !lean_is_exclusive(v_snd_739_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; 
v_unused_925_ = lean_ctor_get(v_snd_739_, 1);
lean_dec(v_unused_925_);
v___x_748_ = v_snd_739_;
v_isShared_749_ = v_isSharedCheck_924_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_fst_746_);
lean_dec(v_snd_739_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_924_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v_fst_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_922_; 
v_fst_750_ = lean_ctor_get(v_snd_743_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v_snd_743_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; 
v_unused_923_ = lean_ctor_get(v_snd_743_, 1);
lean_dec(v_unused_923_);
v___x_752_ = v_snd_743_;
v_isShared_753_ = v_isSharedCheck_922_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_fst_750_);
lean_dec(v_snd_743_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_922_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v_fst_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_920_; 
v_fst_754_ = lean_ctor_get(v_snd_744_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v_snd_744_);
if (v_isSharedCheck_920_ == 0)
{
lean_object* v_unused_921_; 
v_unused_921_ = lean_ctor_get(v_snd_744_, 1);
lean_dec(v_unused_921_);
v___x_756_ = v_snd_744_;
v_isShared_757_ = v_isSharedCheck_920_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_fst_754_);
lean_dec(v_snd_744_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_920_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v_fst_758_; lean_object* v_snd_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_919_; 
v_fst_758_ = lean_ctor_get(v_snd_745_, 0);
v_snd_759_ = lean_ctor_get(v_snd_745_, 1);
v_isSharedCheck_919_ = !lean_is_exclusive(v_snd_745_);
if (v_isSharedCheck_919_ == 0)
{
v___x_761_ = v_snd_745_;
v_isShared_762_ = v_isSharedCheck_919_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_snd_759_);
lean_inc(v_fst_758_);
lean_dec(v_snd_745_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_919_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___y_763_; uint8_t v___y_764_; 
lean_inc(v_fst_758_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(v_fst_758_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
if (v___y_764_ == 0)
{
if (lean_obj_tag(v___y_763_) == 7)
{
lean_object* v_binderType_765_; lean_object* v_body_766_; uint8_t v___x_767_; 
v_binderType_765_ = lean_ctor_get(v___y_763_, 1);
lean_inc_ref(v_binderType_765_);
v_body_766_ = lean_ctor_get(v___y_763_, 2);
lean_inc_ref(v_body_766_);
lean_dec_ref_known(v___y_763_, 3);
v___x_767_ = l_Lean_Expr_hasLooseBVars(v_body_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_768_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1));
v___x_769_ = l_Lean_Expr_isAppOf(v_snd_759_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_772_; 
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v___x_770_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2));
if (v_isShared_762_ == 0)
{
v___x_772_ = v___x_761_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_fst_758_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v_snd_759_);
v___x_772_ = v_reuseFailAlloc_787_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
lean_object* v___x_774_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_772_);
v___x_774_ = v___x_756_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v_fst_754_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v___x_772_);
v___x_774_ = v_reuseFailAlloc_786_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_776_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 1, v___x_774_);
v___x_776_ = v___x_752_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_fst_750_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v___x_774_);
v___x_776_ = v_reuseFailAlloc_785_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_778_; 
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___x_776_);
v___x_778_ = v___x_748_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_fst_746_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v___x_776_);
v___x_778_ = v_reuseFailAlloc_784_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___x_780_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_778_);
lean_ctor_set(v___x_741_, 0, v___x_770_);
v___x_780_ = v___x_741_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_770_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v___x_778_);
v___x_780_ = v_reuseFailAlloc_783_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_781_; uint8_t v_tag_782_; 
v___x_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
v_tag_782_ = 0;
struct lean_results_1 _res = {v___x_781_, v_tag_782_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_788_; 
v___x_788_ = l_Lean_Expr_appArg_x21(v_snd_759_);
if (lean_ptr_tag(v___x_788_) == 6)
{
lean_object* v_body_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v_body_789_ = lean_ctor_get(v___x_788_, 2);
lean_inc_ref(v_body_789_);
lean_dec_ref_known(v___x_788_, 3);
lean_inc_ref(v_binderType_765_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_765_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
if (v___y_791_ == 0)
{
lean_object* v___y_792_; uint8_t v___y_793_; 
lean_inc_ref(v_body_766_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_766_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
if (v___y_793_ == 0)
{
lean_object* v___x_794_; 
lean_inc(v___y_737_);
lean_inc_ref(v___y_736_);
lean_inc(v___y_735_);
lean_inc_ref(v___y_734_);
lean_inc(v___y_733_);
lean_inc_ref(v___y_732_);
lean_inc_ref(v_a_729_);
lean_inc_ref(v_body_789_);
lean_inc_ref(v_body_766_);
lean_inc_ref(v_binderType_765_);
v___x_794_ = lean_apply_11(v_pointwise_725_, v_binderType_765_, v_body_766_, v_body_789_, v_a_729_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, lean_box(0));
if (lean_ptr_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_859_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
v_isSharedCheck_859_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_859_ == 0)
{
v___x_797_ = v___x_794_;
v_isShared_798_ = v_isSharedCheck_859_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_794_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_859_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___y_799_; uint8_t v___y_800_; 
lean_inc(v_a_795_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_a_795_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
lean_inc_ref(v___x_726_);
v___x_801_ = l_Lean_Name_mkStr1(v___x_726_);
v___x_802_ = lean_unsigned_to_nat(3u);
v___x_803_ = l_Lean_Expr_isAppOfArity(v___y_799_, v___x_801_, v___x_802_);
lean_dec(v___x_801_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; lean_object* v___x_806_; 
lean_dec(v___y_799_);
lean_dec(v_a_795_);
lean_dec(v___y_792_);
lean_dec(v___y_790_);
lean_dec_ref(v_body_789_);
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
v___x_804_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2));
if (v_isShared_762_ == 0)
{
v___x_806_ = v___x_761_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_fst_758_);
lean_ctor_set(v_reuseFailAlloc_823_, 1, v_snd_759_);
v___x_806_ = v_reuseFailAlloc_823_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
lean_object* v___x_808_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_806_);
v___x_808_ = v___x_756_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_fst_754_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v___x_806_);
v___x_808_ = v_reuseFailAlloc_822_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
lean_object* v___x_810_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 1, v___x_808_);
v___x_810_ = v___x_752_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_fst_750_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v___x_808_);
v___x_810_ = v_reuseFailAlloc_821_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
lean_object* v___x_812_; 
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___x_810_);
v___x_812_ = v___x_748_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_fst_746_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v___x_810_);
v___x_812_ = v_reuseFailAlloc_820_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
lean_object* v___x_814_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_812_);
lean_ctor_set(v___x_741_, 0, v___x_804_);
v___x_814_ = v___x_741_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v___x_804_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v___x_812_);
v___x_814_ = v_reuseFailAlloc_819_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_object* v___x_816_; 
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 0, v___x_814_);
v___x_816_ = v___x_797_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v___x_814_);
v___x_816_ = v_reuseFailAlloc_818_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
uint8_t v_tag_817_; 
v_tag_817_ = 0;
struct lean_results_1 _res = {v___x_816_, v_tag_817_};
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
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; uint8_t v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_840_; 
lean_dec(v_snd_759_);
lean_dec(v_fst_758_);
v___x_824_ = l_Lean_Expr_appArg_x21(v___y_799_);
lean_dec(v___y_799_);
v___x_825_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__4));
v___x_826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_826_, 0, v___y_792_);
lean_ctor_set(v___x_826_, 1, v___x_727_);
lean_inc_ref(v___x_826_);
v___x_827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_827_, 0, v___y_790_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = l_Lean_mkConst(v___x_825_, v___x_827_);
v___x_829_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__6));
v___x_830_ = 0;
lean_inc_ref_n(v_body_766_, 2);
lean_inc_ref(v_binderType_765_);
v___x_831_ = l_Lean_Expr_lam___override(v___x_829_, v_binderType_765_, v_body_766_, v___x_830_);
lean_inc_ref_n(v_a_729_, 2);
lean_inc(v_fst_754_);
lean_inc(v_fst_750_);
v___x_832_ = l_Lean_mkApp6(v___x_828_, v_binderType_765_, v___x_831_, v_fst_750_, v_fst_754_, v_fst_746_, v_a_729_);
v___x_833_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__7));
v___x_834_ = l_Lean_Name_mkStr2(v___x_726_, v___x_833_);
v___x_835_ = l_Lean_mkConst(v___x_834_, v___x_826_);
v___x_836_ = l_Lean_Expr_app___override(v_fst_750_, v_a_729_);
v___x_837_ = l_Lean_Expr_app___override(v_fst_754_, v_a_729_);
lean_inc_ref(v___x_824_);
lean_inc_ref(v___x_836_);
v___x_838_ = l_Lean_mkApp6(v___x_835_, v_body_766_, v___x_836_, v___x_837_, v___x_824_, v___x_832_, v_a_795_);
if (v_isShared_762_ == 0)
{
lean_ctor_set(v___x_761_, 1, v_body_789_);
lean_ctor_set(v___x_761_, 0, v_body_766_);
v___x_840_ = v___x_761_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_body_766_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_body_789_);
v___x_840_ = v_reuseFailAlloc_857_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
lean_object* v___x_842_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_840_);
lean_ctor_set(v___x_756_, 0, v___x_824_);
v___x_842_ = v___x_756_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_824_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v___x_840_);
v___x_842_ = v_reuseFailAlloc_856_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
lean_object* v___x_844_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 1, v___x_842_);
lean_ctor_set(v___x_752_, 0, v___x_836_);
v___x_844_ = v___x_752_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_836_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v___x_842_);
v___x_844_ = v_reuseFailAlloc_855_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
lean_object* v___x_846_; 
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___x_844_);
lean_ctor_set(v___x_748_, 0, v___x_838_);
v___x_846_ = v___x_748_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_838_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v___x_844_);
v___x_846_ = v_reuseFailAlloc_854_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_848_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_846_);
lean_ctor_set(v___x_741_, 0, v___x_728_);
v___x_848_ = v___x_741_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_728_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v___x_846_);
v___x_848_ = v_reuseFailAlloc_853_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
if (v_isShared_798_ == 0)
{
lean_ctor_set_tag(v___x_797_, 1);
lean_ctor_set(v___x_797_, 0, v___x_848_);
v___x_850_ = v___x_797_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_848_);
v___x_850_ = v_reuseFailAlloc_852_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
uint8_t v_tag_851_; 
v_tag_851_ = 0;
struct lean_results_1 _res = {v___x_850_, v_tag_851_};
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
uint8_t v_tag_858_; 
lean_del_object(v___x_797_);
lean_dec(v_a_795_);
lean_dec(v___y_792_);
lean_dec(v___y_790_);
lean_dec_ref(v_body_789_);
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_del_object(v___x_761_);
lean_dec(v_snd_759_);
lean_dec(v_fst_758_);
lean_del_object(v___x_756_);
lean_dec(v_fst_754_);
lean_del_object(v___x_752_);
lean_dec(v_fst_750_);
lean_del_object(v___x_748_);
lean_dec(v_fst_746_);
lean_del_object(v___x_741_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
v_tag_858_ = 1;
struct lean_results_1 _res = {v___y_799_, v_tag_858_};
return _res;
}
}
}
else
{
lean_object* v_a_860_; uint8_t v_tag_861_; 
lean_dec(v___y_792_);
lean_dec(v___y_790_);
lean_dec_ref(v_body_789_);
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_del_object(v___x_761_);
lean_dec(v_snd_759_);
lean_dec(v_fst_758_);
lean_del_object(v___x_756_);
lean_dec(v_fst_754_);
lean_del_object(v___x_752_);
lean_dec(v_fst_750_);
lean_del_object(v___x_748_);
lean_dec(v_fst_746_);
lean_del_object(v___x_741_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
v_a_860_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_860_);
lean_dec_ref_known(v___x_794_, 1);
v_tag_861_ = 1;
struct lean_results_1 _res = {v_a_860_, v_tag_861_};
return _res;
}
}
else
{
uint8_t v_tag_862_; 
lean_dec(v___y_790_);
lean_dec_ref(v_body_789_);
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_del_object(v___x_761_);
lean_dec(v_snd_759_);
lean_dec(v_fst_758_);
lean_del_object(v___x_756_);
lean_dec(v_fst_754_);
lean_del_object(v___x_752_);
lean_dec(v_fst_750_);
lean_del_object(v___x_748_);
lean_dec(v_fst_746_);
lean_del_object(v___x_741_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v_tag_862_ = 1;
struct lean_results_1 _res = {v___y_792_, v_tag_862_};
return _res;
}
}
else
{
uint8_t v_tag_863_; 
lean_dec_ref(v_body_789_);
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_del_object(v___x_761_);
lean_dec(v_snd_759_);
lean_dec(v_fst_758_);
lean_del_object(v___x_756_);
lean_dec(v_fst_754_);
lean_del_object(v___x_752_);
lean_dec(v_fst_750_);
lean_del_object(v___x_748_);
lean_dec(v_fst_746_);
lean_del_object(v___x_741_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v_tag_863_ = 1;
struct lean_results_1 _res = {v___y_790_, v_tag_863_};
return _res;
}
}
else
{
lean_object* v___x_864_; lean_object* v___x_866_; 
lean_dec_ref(v___x_788_);
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v___x_864_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2));
if (v_isShared_762_ == 0)
{
v___x_866_ = v___x_761_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v_fst_758_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_snd_759_);
v___x_866_ = v_reuseFailAlloc_881_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_866_);
v___x_868_ = v___x_756_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_fst_754_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v___x_866_);
v___x_868_ = v_reuseFailAlloc_880_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
lean_object* v___x_870_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 1, v___x_868_);
v___x_870_ = v___x_752_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_fst_750_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v___x_868_);
v___x_870_ = v_reuseFailAlloc_879_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_872_; 
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___x_870_);
v___x_872_ = v___x_748_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_fst_746_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v___x_870_);
v___x_872_ = v_reuseFailAlloc_878_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_874_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_872_);
lean_ctor_set(v___x_741_, 0, v___x_864_);
v___x_874_ = v___x_741_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_872_);
v___x_874_ = v_reuseFailAlloc_877_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_875_; uint8_t v_tag_876_; 
v___x_875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_875_, 0, v___x_874_);
v_tag_876_ = 0;
struct lean_results_1 _res = {v___x_875_, v_tag_876_};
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
lean_object* v___x_882_; lean_object* v___x_884_; 
lean_dec_ref(v_body_766_);
lean_dec_ref(v_binderType_765_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v___x_882_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2));
if (v_isShared_762_ == 0)
{
v___x_884_ = v___x_761_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_fst_758_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v_snd_759_);
v___x_884_ = v_reuseFailAlloc_899_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
lean_object* v___x_886_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_884_);
v___x_886_ = v___x_756_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_fst_754_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v___x_884_);
v___x_886_ = v_reuseFailAlloc_898_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
lean_object* v___x_888_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 1, v___x_886_);
v___x_888_ = v___x_752_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_fst_750_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v___x_886_);
v___x_888_ = v_reuseFailAlloc_897_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_890_; 
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___x_888_);
v___x_890_ = v___x_748_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_fst_746_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v___x_888_);
v___x_890_ = v_reuseFailAlloc_896_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_892_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_890_);
lean_ctor_set(v___x_741_, 0, v___x_882_);
v___x_892_ = v___x_741_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v___x_890_);
v___x_892_ = v_reuseFailAlloc_895_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
lean_object* v___x_893_; uint8_t v_tag_894_; 
v___x_893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
v_tag_894_ = 0;
struct lean_results_1 _res = {v___x_893_, v_tag_894_};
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
lean_object* v___x_900_; lean_object* v___x_902_; 
lean_dec(v___y_763_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v___x_900_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__2));
if (v_isShared_762_ == 0)
{
v___x_902_ = v___x_761_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_fst_758_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_snd_759_);
v___x_902_ = v_reuseFailAlloc_917_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
lean_object* v___x_904_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v___x_902_);
v___x_904_ = v___x_756_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_fst_754_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v___x_902_);
v___x_904_ = v_reuseFailAlloc_916_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
lean_object* v___x_906_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 1, v___x_904_);
v___x_906_ = v___x_752_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v_fst_750_);
lean_ctor_set(v_reuseFailAlloc_915_, 1, v___x_904_);
v___x_906_ = v_reuseFailAlloc_915_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
lean_object* v___x_908_; 
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___x_906_);
v___x_908_ = v___x_748_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_fst_746_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v___x_906_);
v___x_908_ = v_reuseFailAlloc_914_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_910_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v___x_908_);
lean_ctor_set(v___x_741_, 0, v___x_900_);
v___x_910_ = v___x_741_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v___x_900_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v___x_908_);
v___x_910_ = v_reuseFailAlloc_913_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_911_; uint8_t v_tag_912_; 
v___x_911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_911_, 0, v___x_910_);
v_tag_912_ = 0;
struct lean_results_1 _res = {v___x_911_, v_tag_912_};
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
uint8_t v_tag_918_; 
lean_del_object(v___x_761_);
lean_dec(v_snd_759_);
lean_dec(v_fst_758_);
lean_del_object(v___x_756_);
lean_dec(v_fst_754_);
lean_del_object(v___x_752_);
lean_dec(v_fst_750_);
lean_del_object(v___x_748_);
lean_dec(v_fst_746_);
lean_del_object(v___x_741_);
lean_dec_ref(v_a_729_);
lean_dec(v___x_728_);
lean_dec(v___x_727_);
lean_dec_ref(v___x_726_);
lean_dec_ref(v_pointwise_725_);
v_tag_918_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_918_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___boxed(lean_object* v_pointwise_928_, lean_object* v___x_929_, lean_object* v___x_930_, lean_object* v___x_931_, lean_object* v_a_932_, lean_object* v_x_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_){
_start:
{
lean_object* v_res_942_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0(v_pointwise_928_, v___x_929_, v___x_930_, v___x_931_, v_a_932_, v_x_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v___y_940_);
lean_dec_ref(v___y_939_);
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
return v_res_942_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4(void){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_949_ = lean_box(0);
v___x_950_ = l_Lean_Level_succ___override(v___x_949_);
return v___x_950_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = lean_box(0);
v___x_952_ = l_Lean_mkSort(v___x_951_);
return v___x_952_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__6(void){
_start:
{
lean_object* v___x_953_; 
v___x_953_ = l_instMonadEIO___redArg();
return v___x_953_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__7(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__6, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__6_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__6);
v___x_955_ = l_StateRefT_x27_instMonad___redArg(v___x_954_);
return v___x_955_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f(lean_object* v_goal_964_, lean_object* v_target_965_, lean_object* v_pre_966_, lean_object* v_numBase_967_, lean_object* v_pointwise_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_){
_start:
{
lean_object* v___y_977_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v___y_981_; lean_object* v___y_982_; lean_object* v___x_1019_; lean_object* v_toApplicative_1020_; lean_object* v_toFunctor_1021_; lean_object* v_toSeq_1022_; lean_object* v_toSeqLeft_1023_; lean_object* v_toSeqRight_1024_; lean_object* v___f_1025_; lean_object* v___f_1026_; lean_object* v___f_1027_; lean_object* v___f_1028_; lean_object* v___x_1029_; lean_object* v___f_1030_; lean_object* v___f_1031_; lean_object* v___f_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v_toApplicative_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1124_; 
v___x_1019_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__7, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__7_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__7);
v_toApplicative_1020_ = lean_ctor_get(v___x_1019_, 0);
v_toFunctor_1021_ = lean_ctor_get(v_toApplicative_1020_, 0);
v_toSeq_1022_ = lean_ctor_get(v_toApplicative_1020_, 2);
v_toSeqLeft_1023_ = lean_ctor_get(v_toApplicative_1020_, 3);
v_toSeqRight_1024_ = lean_ctor_get(v_toApplicative_1020_, 4);
v___f_1025_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__8));
v___f_1026_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__9));
lean_inc_ref_n(v_toFunctor_1021_, 2);
v___f_1027_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1027_, 0, v_toFunctor_1021_);
v___f_1028_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1028_, 0, v_toFunctor_1021_);
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___f_1027_);
lean_ctor_set(v___x_1029_, 1, v___f_1028_);
lean_inc(v_toSeqRight_1024_);
v___f_1030_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1030_, 0, v_toSeqRight_1024_);
lean_inc(v_toSeqLeft_1023_);
v___f_1031_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1031_, 0, v_toSeqLeft_1023_);
lean_inc(v_toSeq_1022_);
v___f_1032_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1032_, 0, v_toSeq_1022_);
v___x_1033_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1029_);
lean_ctor_set(v___x_1033_, 1, v___f_1025_);
lean_ctor_set(v___x_1033_, 2, v___f_1032_);
lean_ctor_set(v___x_1033_, 3, v___f_1031_);
lean_ctor_set(v___x_1033_, 4, v___f_1030_);
v___x_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
lean_ctor_set(v___x_1034_, 1, v___f_1026_);
v___x_1035_ = l_StateRefT_x27_instMonad___redArg(v___x_1034_);
v_toApplicative_1036_ = lean_ctor_get(v___x_1035_, 0);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___x_1035_);
if (v_isSharedCheck_1124_ == 0)
{
lean_object* v_unused_1125_; 
v_unused_1125_ = lean_ctor_get(v___x_1035_, 1);
lean_dec(v_unused_1125_);
v___x_1038_ = v___x_1035_;
v_isShared_1039_ = v_isSharedCheck_1124_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_toApplicative_1036_);
lean_dec(v___x_1035_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1124_;
goto v_resetjp_1037_;
}
v___jp_976_:
{
lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_983_ = lean_array_get_size(v___y_982_);
v___x_984_ = lean_nat_dec_lt(v___y_981_, v___x_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; uint8_t v_tag_986_; 
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec(v___y_980_);
lean_dec(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v___x_985_ = lean_box(0);
v_tag_986_ = 0;
struct lean_results_1 _res = {v___x_985_, v_tag_986_};
return _res;
}
else
{
uint8_t v___x_987_; 
v___x_987_ = lean_nat_dec_lt(v___y_979_, v___x_983_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; uint8_t v_tag_989_; 
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec(v___y_980_);
lean_dec(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v___x_988_ = lean_box(0);
v_tag_989_ = 0;
struct lean_results_1 _res = {v___x_988_, v_tag_989_};
return _res;
}
else
{
lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_990_ = lean_unsigned_to_nat(3u);
v___x_991_ = lean_nat_dec_lt(v___x_990_, v___x_983_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; uint8_t v_tag_993_; 
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec(v___y_980_);
lean_dec(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v___x_992_ = lean_box(0);
v_tag_993_ = 0;
struct lean_results_1 _res = {v___x_992_, v_tag_993_};
return _res;
}
else
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___y_997_; uint8_t v___y_998_; 
v___x_994_ = lean_array_fget(v___y_982_, v___y_981_);
v___x_995_ = lean_array_fget(v___y_982_, v___y_979_);
v___x_996_ = lean_array_fget(v___y_982_, v___x_990_);
lean_dec_ref(v___y_982_);
lean_inc(v___x_994_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___x_994_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v___x_999_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__1));
v___x_1000_ = l_Lean_Expr_getAppFn(v_target_965_);
v___x_1001_ = l_Lean_Expr_bvar___override(v___y_981_);
lean_inc(v___x_996_);
lean_inc(v___x_995_);
lean_inc_n(v___x_994_, 3);
lean_inc_ref(v___x_1000_);
v___x_1002_ = l_Lean_mkApp4(v___x_1000_, v___x_994_, v___x_995_, v___x_1001_, v___x_996_);
v___x_1003_ = 0;
v___x_1004_ = l_Lean_Expr_lam___override(v___x_999_, v___x_994_, v___x_1002_, v___x_1003_);
v___x_1005_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__3));
v___x_1006_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4);
v___x_1007_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1006_);
lean_ctor_set(v___x_1007_, 1, v___y_978_);
v___x_1008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___y_997_);
lean_ctor_set(v___x_1008_, 1, v___x_1007_);
v___x_1009_ = l_Lean_mkConst(v___x_1005_, v___x_1008_);
v___x_1010_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5);
lean_inc(v___y_977_);
v___x_1011_ = l_Lean_mkApp6(v___x_1009_, v___x_994_, v___x_1010_, v_pre_966_, v___y_977_, v___x_1004_, v___y_980_);
v___x_1012_ = l_Lean_mkApp4(v___x_1000_, v___x_994_, v___x_995_, v___y_977_, v___x_996_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_goal_964_, v___x_1012_, v___x_1011_, v_a_971_, v_a_972_, v_a_973_, v_a_974_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_object* v___x_1015_; uint8_t v_tag_1016_; 
v___x_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1015_, 0, v___y_1013_);
v_tag_1016_ = 0;
struct lean_results_1 _res = {v___x_1015_, v_tag_1016_};
return _res;
}
else
{
uint8_t v_tag_1017_; 
v_tag_1017_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1017_};
return _res;
}
}
else
{
uint8_t v_tag_1018_; 
lean_dec(v___x_996_);
lean_dec(v___x_995_);
lean_dec(v___x_994_);
lean_dec(v___y_981_);
lean_dec(v___y_980_);
lean_dec(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v_tag_1018_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1018_};
return _res;
}
}
}
}
}
v_resetjp_1037_:
{
lean_object* v_toFunctor_1040_; lean_object* v_toSeq_1041_; lean_object* v_toSeqLeft_1042_; lean_object* v_toSeqRight_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1122_; 
v_toFunctor_1040_ = lean_ctor_get(v_toApplicative_1036_, 0);
v_toSeq_1041_ = lean_ctor_get(v_toApplicative_1036_, 2);
v_toSeqLeft_1042_ = lean_ctor_get(v_toApplicative_1036_, 3);
v_toSeqRight_1043_ = lean_ctor_get(v_toApplicative_1036_, 4);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_toApplicative_1036_);
if (v_isSharedCheck_1122_ == 0)
{
lean_object* v_unused_1123_; 
v_unused_1123_ = lean_ctor_get(v_toApplicative_1036_, 1);
lean_dec(v_unused_1123_);
v___x_1045_ = v_toApplicative_1036_;
v_isShared_1046_ = v_isSharedCheck_1122_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_toSeqRight_1043_);
lean_inc(v_toSeqLeft_1042_);
lean_inc(v_toSeq_1041_);
lean_inc(v_toFunctor_1040_);
lean_dec(v_toApplicative_1036_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1122_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___f_1047_; lean_object* v___f_1048_; lean_object* v___f_1049_; lean_object* v___f_1050_; lean_object* v___x_1051_; lean_object* v___f_1052_; lean_object* v___f_1053_; lean_object* v___f_1054_; lean_object* v___x_1056_; 
v___f_1047_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__10));
v___f_1048_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__11));
lean_inc_ref(v_toFunctor_1040_);
v___f_1049_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1049_, 0, v_toFunctor_1040_);
v___f_1050_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1050_, 0, v_toFunctor_1040_);
v___x_1051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___f_1049_);
lean_ctor_set(v___x_1051_, 1, v___f_1050_);
v___f_1052_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1052_, 0, v_toSeqRight_1043_);
v___f_1053_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1053_, 0, v_toSeqLeft_1042_);
v___f_1054_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1054_, 0, v_toSeq_1041_);
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 4, v___f_1052_);
lean_ctor_set(v___x_1045_, 3, v___f_1053_);
lean_ctor_set(v___x_1045_, 2, v___f_1054_);
lean_ctor_set(v___x_1045_, 1, v___f_1047_);
lean_ctor_set(v___x_1045_, 0, v___x_1051_);
v___x_1056_ = v___x_1045_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v___x_1051_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v___f_1047_);
lean_ctor_set(v_reuseFailAlloc_1121_, 2, v___f_1054_);
lean_ctor_set(v_reuseFailAlloc_1121_, 3, v___f_1053_);
lean_ctor_set(v_reuseFailAlloc_1121_, 4, v___f_1052_);
v___x_1056_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1058_; 
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 1, v___f_1048_);
lean_ctor_set(v___x_1038_, 0, v___x_1056_);
v___x_1058_ = v___x_1038_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v___f_1048_);
v___x_1058_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___y_1062_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1059_ = l_StateRefT_x27_instMonad___redArg(v___x_1058_);
v___x_1060_ = l_ReaderT_instMonad___redArg(v___x_1059_);
v___x_1113_ = l_Lean_Expr_getAppNumArgs(v_pre_966_);
v___x_1114_ = lean_nat_dec_lt(v_numBase_967_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; uint8_t v_tag_1116_; 
lean_dec(v___x_1113_);
lean_dec_ref(v___x_1060_);
lean_dec_ref(v_pointwise_968_);
lean_dec(v_numBase_967_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v___x_1115_ = lean_box(0);
v_tag_1116_ = 0;
struct lean_results_1 _res = {v___x_1115_, v_tag_1116_};
return _res;
}
else
{
uint8_t v___x_1117_; 
v___x_1117_ = l_Lean_Expr_isApp(v_pre_966_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; 
lean_dec(v___x_1113_);
v___x_1118_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_1062_ = v___x_1118_;
goto v___jp_1061_;
}
else
{
lean_object* v___x_1119_; 
v___x_1119_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1113_, v_pre_966_);
lean_dec(v___x_1113_);
v___y_1062_ = v___x_1119_;
goto v___jp_1061_;
}
}
v___jp_1061_:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1063_ = lean_unsigned_to_nat(0u);
v___x_1064_ = lean_array_get_size(v___y_1062_);
v___x_1065_ = lean_nat_dec_lt(v___x_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; uint8_t v_tag_1067_; 
lean_dec_ref(v___y_1062_);
lean_dec_ref(v___x_1060_);
lean_dec_ref(v_pointwise_968_);
lean_dec(v_numBase_967_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v___x_1066_ = lean_box(0);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v___x_1066_, v_tag_1067_};
return _res;
}
else
{
lean_object* v___x_1068_; uint8_t v___x_1069_; 
v___x_1068_ = lean_unsigned_to_nat(1u);
v___x_1069_ = lean_nat_dec_lt(v___x_1068_, v___x_1064_);
if (v___x_1069_ == 0)
{
lean_object* v___x_1070_; uint8_t v_tag_1071_; 
lean_dec_ref(v___y_1062_);
lean_dec_ref(v___x_1060_);
lean_dec_ref(v_pointwise_968_);
lean_dec(v_numBase_967_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v___x_1070_ = lean_box(0);
v_tag_1071_ = 0;
struct lean_results_1 _res = {v___x_1070_, v_tag_1071_};
return _res;
}
else
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v_curApp_1076_; lean_object* v___y_1077_; uint8_t v___y_1078_; 
v___x_1072_ = lean_array_fget(v___y_1062_, v___x_1063_);
v___x_1073_ = lean_array_fget(v___y_1062_, v___x_1068_);
v___x_1074_ = l_Lean_Expr_getAppFn(v_pre_966_);
lean_inc(v_numBase_967_);
v___x_1075_ = l_Array_extract___redArg(v___y_1062_, v___x_1063_, v_numBase_967_);
v_curApp_1076_ = l_Lean_mkAppN(v___x_1074_, v___x_1075_);
lean_dec_ref(v___x_1075_);
lean_inc(v___x_1072_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___x_1072_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___f_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; size_t v_sz_1093_; size_t v___x_1094_; lean_object* v___x_12128__overap_1095_; lean_object* v___x_1096_; 
v___x_1079_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__0));
v___x_1080_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13));
v___x_1081_ = lean_box(0);
v___x_1082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1082_, 0, v___y_1077_);
lean_ctor_set(v___x_1082_, 1, v___x_1081_);
v___x_1083_ = l_Lean_mkConst(v___x_1080_, v___x_1082_);
lean_inc_ref_n(v_curApp_1076_, 2);
lean_inc(v___x_1072_);
v___x_1084_ = l_Lean_mkAppB(v___x_1083_, v___x_1072_, v_curApp_1076_);
v___x_1085_ = l_Array_extract___redArg(v___y_1062_, v_numBase_967_, v___x_1064_);
lean_dec_ref(v___y_1062_);
v___x_1086_ = lean_box(0);
v___f_1087_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___boxed), 14, 4);
lean_closure_set(v___f_1087_, 0, v_pointwise_968_);
lean_closure_set(v___f_1087_, 1, v___x_1079_);
lean_closure_set(v___f_1087_, 2, v___x_1081_);
lean_closure_set(v___f_1087_, 3, v___x_1086_);
v___x_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1072_);
lean_ctor_set(v___x_1088_, 1, v___x_1073_);
v___x_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1089_, 0, v_curApp_1076_);
lean_ctor_set(v___x_1089_, 1, v___x_1088_);
v___x_1090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1090_, 0, v_curApp_1076_);
lean_ctor_set(v___x_1090_, 1, v___x_1089_);
v___x_1091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1084_);
lean_ctor_set(v___x_1091_, 1, v___x_1090_);
v___x_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1086_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
v_sz_1093_ = lean_array_size(v___x_1085_);
v___x_1094_ = ((size_t)0ULL);
v___x_12128__overap_1095_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1060_, v___x_1085_, v___f_1087_, v_sz_1093_, v___x_1094_, v___x_1092_);
lean_inc(v_a_974_);
lean_inc_ref(v_a_973_);
lean_inc(v_a_972_);
lean_inc_ref(v_a_971_);
lean_inc(v_a_970_);
lean_inc_ref(v_a_969_);
v___x_1096_ = lean_apply_7(v___x_12128__overap_1095_, v_a_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_, lean_box(0));
if (lean_ptr_tag(v___x_1096_) == 0)
{
lean_object* v_a_1097_; lean_object* v_fst_1098_; 
v_a_1097_ = lean_ctor_get(v___x_1096_, 0);
lean_inc(v_a_1097_);
lean_dec_ref_known(v___x_1096_, 1);
v_fst_1098_ = lean_ctor_get(v_a_1097_, 0);
if (!lean_is_scalar(v_fst_1098_))
{
lean_object* v_val_1108_; uint8_t v_tag_1109_; 
lean_inc_ref(v_fst_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v_val_1108_ = lean_ctor_get(v_fst_1098_, 0);
lean_inc(v_val_1108_);
lean_dec_ref_known(v_fst_1098_, 1);
v_tag_1109_ = 0;
struct lean_results_1 _res = {v_val_1108_, v_tag_1109_};
return _res;
}
else
{
lean_object* v_snd_1099_; lean_object* v_snd_1100_; lean_object* v_snd_1101_; lean_object* v_fst_1102_; lean_object* v_fst_1103_; uint8_t v___x_1104_; 
v_snd_1099_ = lean_ctor_get(v_a_1097_, 1);
lean_inc(v_snd_1099_);
lean_dec(v_a_1097_);
v_snd_1100_ = lean_ctor_get(v_snd_1099_, 1);
v_snd_1101_ = lean_ctor_get(v_snd_1100_, 1);
lean_inc(v_snd_1101_);
v_fst_1102_ = lean_ctor_get(v_snd_1099_, 0);
lean_inc(v_fst_1102_);
lean_dec(v_snd_1099_);
v_fst_1103_ = lean_ctor_get(v_snd_1101_, 0);
lean_inc(v_fst_1103_);
lean_dec(v_snd_1101_);
v___x_1104_ = l_Lean_Expr_isApp(v_target_965_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; 
v___x_1105_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_977_ = v_fst_1103_;
v___y_978_ = v___x_1081_;
v___y_979_ = v___x_1068_;
v___y_980_ = v_fst_1102_;
v___y_981_ = v___x_1063_;
v___y_982_ = v___x_1105_;
goto v___jp_976_;
}
else
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1106_ = l_Lean_Expr_getAppNumArgs(v_target_965_);
v___x_1107_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1106_, v_target_965_);
lean_dec(v___x_1106_);
v___y_977_ = v_fst_1103_;
v___y_978_ = v___x_1081_;
v___y_979_ = v___x_1068_;
v___y_980_ = v_fst_1102_;
v___y_981_ = v___x_1063_;
v___y_982_ = v___x_1107_;
goto v___jp_976_;
}
}
}
else
{
lean_object* v_a_1110_; uint8_t v_tag_1111_; 
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v_a_1110_ = lean_ctor_get(v___x_1096_, 0);
lean_inc(v_a_1110_);
lean_dec_ref_known(v___x_1096_, 1);
v_tag_1111_ = 1;
struct lean_results_1 _res = {v_a_1110_, v_tag_1111_};
return _res;
}
}
else
{
uint8_t v_tag_1112_; 
lean_dec_ref(v_curApp_1076_);
lean_dec(v___x_1073_);
lean_dec(v___x_1072_);
lean_dec_ref(v___y_1062_);
lean_dec_ref(v___x_1060_);
lean_dec_ref(v_pointwise_968_);
lean_dec(v_numBase_967_);
lean_dec_ref(v_pre_966_);
lean_dec(v_goal_964_);
v_tag_1112_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1112_};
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___boxed(lean_object* v_goal_1126_, lean_object* v_target_1127_, lean_object* v_pre_1128_, lean_object* v_numBase_1129_, lean_object* v_pointwise_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f(v_goal_1126_, v_target_1127_, v_pre_1128_, v_numBase_1129_, v_pointwise_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec_ref(v_a_1133_);
lean_dec(v_a_1132_);
lean_dec_ref(v_a_1131_);
lean_dec_ref(v_target_1127_);
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0(lean_object* v_as_1149_, size_t v_sz_1150_, size_t v_i_1151_, lean_object* v_b_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
uint8_t v___x_1160_; 
v___x_1160_ = lean_usize_dec_lt(v_i_1151_, v_sz_1150_);
if (v___x_1160_ == 0)
{
uint8_t v_tag_1161_; 
v_tag_1161_ = 0;
struct lean_results_1 _res = {v_b_1152_, v_tag_1161_};
return _res;
}
else
{
lean_object* v_snd_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1353_; 
v_snd_1162_ = lean_ctor_get(v_b_1152_, 1);
v_isSharedCheck_1353_ = !lean_is_exclusive(v_b_1152_);
if (v_isSharedCheck_1353_ == 0)
{
lean_object* v_unused_1354_; 
v_unused_1354_ = lean_ctor_get(v_b_1152_, 0);
lean_dec(v_unused_1354_);
v___x_1164_ = v_b_1152_;
v_isShared_1165_ = v_isSharedCheck_1353_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_snd_1162_);
lean_dec(v_b_1152_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1353_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v_snd_1166_; lean_object* v_snd_1167_; lean_object* v_snd_1168_; lean_object* v_fst_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1351_; 
v_snd_1166_ = lean_ctor_get(v_snd_1162_, 1);
lean_inc(v_snd_1166_);
v_snd_1167_ = lean_ctor_get(v_snd_1166_, 1);
lean_inc(v_snd_1167_);
v_snd_1168_ = lean_ctor_get(v_snd_1167_, 1);
lean_inc(v_snd_1168_);
v_fst_1169_ = lean_ctor_get(v_snd_1162_, 0);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_snd_1162_);
if (v_isSharedCheck_1351_ == 0)
{
lean_object* v_unused_1352_; 
v_unused_1352_ = lean_ctor_get(v_snd_1162_, 1);
lean_dec(v_unused_1352_);
v___x_1171_ = v_snd_1162_;
v_isShared_1172_ = v_isSharedCheck_1351_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_fst_1169_);
lean_dec(v_snd_1162_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1351_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v_fst_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1349_; 
v_fst_1173_ = lean_ctor_get(v_snd_1166_, 0);
v_isSharedCheck_1349_ = !lean_is_exclusive(v_snd_1166_);
if (v_isSharedCheck_1349_ == 0)
{
lean_object* v_unused_1350_; 
v_unused_1350_ = lean_ctor_get(v_snd_1166_, 1);
lean_dec(v_unused_1350_);
v___x_1175_ = v_snd_1166_;
v_isShared_1176_ = v_isSharedCheck_1349_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_fst_1173_);
lean_dec(v_snd_1166_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1349_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v_fst_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1347_; 
v_fst_1177_ = lean_ctor_get(v_snd_1167_, 0);
v_isSharedCheck_1347_ = !lean_is_exclusive(v_snd_1167_);
if (v_isSharedCheck_1347_ == 0)
{
lean_object* v_unused_1348_; 
v_unused_1348_ = lean_ctor_get(v_snd_1167_, 1);
lean_dec(v_unused_1348_);
v___x_1179_ = v_snd_1167_;
v_isShared_1180_ = v_isSharedCheck_1347_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_fst_1177_);
lean_dec(v_snd_1167_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1347_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v_fst_1181_; lean_object* v_snd_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1346_; 
v_fst_1181_ = lean_ctor_get(v_snd_1168_, 0);
v_snd_1182_ = lean_ctor_get(v_snd_1168_, 1);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_snd_1168_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1184_ = v_snd_1168_;
v_isShared_1185_ = v_isSharedCheck_1346_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_snd_1182_);
lean_inc(v_fst_1181_);
lean_dec(v_snd_1168_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1346_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v_a_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
v___x_1186_ = lean_box(0);
v___x_1187_ = lean_box(0);
v_a_1188_ = lean_array_uget_borrowed(v_as_1149_, v_i_1151_);
lean_inc(v_fst_1181_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(v_fst_1181_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
if (lean_obj_tag(v___y_1189_) == 7)
{
lean_object* v_binderType_1191_; lean_object* v_body_1192_; uint8_t v___x_1193_; 
v_binderType_1191_ = lean_ctor_get(v___y_1189_, 1);
lean_inc_ref(v_binderType_1191_);
v_body_1192_ = lean_ctor_get(v___y_1189_, 2);
lean_inc_ref(v_body_1192_);
lean_dec_ref_known(v___y_1189_, 3);
v___x_1193_ = l_Lean_Expr_hasLooseBVars(v_body_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; uint8_t v___x_1195_; 
v___x_1194_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1));
v___x_1195_ = l_Lean_Expr_isAppOf(v_snd_1182_, v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1198_; 
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
v___x_1196_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1185_ == 0)
{
v___x_1198_ = v___x_1184_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_fst_1181_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v_snd_1182_);
v___x_1198_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
lean_object* v___x_1200_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1198_);
v___x_1200_ = v___x_1179_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_fst_1177_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1202_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1200_);
v___x_1202_ = v___x_1175_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_fst_1173_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v___x_1200_);
v___x_1202_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1204_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v___x_1202_);
v___x_1204_ = v___x_1171_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v_fst_1169_);
lean_ctor_set(v_reuseFailAlloc_1209_, 1, v___x_1202_);
v___x_1204_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1206_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 1, v___x_1204_);
lean_ctor_set(v___x_1164_, 0, v___x_1196_);
v___x_1206_ = v___x_1164_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v___x_1204_);
v___x_1206_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
uint8_t v_tag_1207_; 
v_tag_1207_ = 0;
struct lean_results_1 _res = {v___x_1206_, v_tag_1207_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_Expr_appArg_x21(v_snd_1182_);
if (lean_ptr_tag(v___x_1213_) == 6)
{
lean_object* v_body_1214_; lean_object* v___y_1215_; uint8_t v___y_1216_; 
v_body_1214_ = lean_ctor_get(v___x_1213_, 2);
lean_inc_ref(v_body_1214_);
lean_dec_ref_known(v___x_1213_, 3);
lean_inc_ref(v_binderType_1191_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1191_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
lean_object* v___y_1217_; uint8_t v___y_1218_; 
lean_inc_ref(v_body_1192_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1192_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1217_ = _res.v0;
v___y_1218_ = _res.v1;
}
if (v___y_1218_ == 0)
{
lean_object* v___y_1219_; uint8_t v___y_1220_; 
lean_inc_ref(v_binderType_1191_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1191_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1219_ = _res.v0;
v___y_1220_ = _res.v1;
}
if (v___y_1220_ == 0)
{
lean_object* v___y_1221_; uint8_t v___y_1222_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v___y_1219_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1221_ = _res.v0;
v___y_1222_ = _res.v1;
}
if (v___y_1222_ == 0)
{
lean_object* v___y_1223_; uint8_t v___y_1224_; 
lean_inc_ref(v_body_1192_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1192_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
if (v___y_1224_ == 0)
{
lean_object* v___y_1225_; uint8_t v___y_1226_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v___y_1223_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
if (v___y_1226_ == 0)
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; 
v___x_1227_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__2));
v___x_1228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1228_, 0, v___y_1225_);
lean_ctor_set(v___x_1228_, 1, v___x_1186_);
v___x_1229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1229_, 0, v___y_1221_);
lean_ctor_set(v___x_1229_, 1, v___x_1228_);
v___x_1230_ = l_Lean_mkConst(v___x_1227_, v___x_1229_);
lean_inc(v_a_1188_);
lean_inc_ref(v_body_1214_);
lean_inc_ref(v_body_1192_);
lean_inc_ref(v_binderType_1191_);
v___x_1231_ = l_Lean_mkApp4(v___x_1230_, v_binderType_1191_, v_body_1192_, v_body_1214_, v_a_1188_);
lean_inc_ref(v___x_1231_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___x_1231_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1232_ = _res.v0;
v___y_1233_ = _res.v1;
}
if (v___y_1233_ == 0)
{
lean_object* v___x_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
v___x_1234_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__1));
v___x_1235_ = lean_unsigned_to_nat(3u);
v___x_1236_ = l_Lean_Expr_isAppOfArity(v___y_1232_, v___x_1234_, v___x_1235_);
if (v___x_1236_ == 0)
{
lean_object* v___x_1237_; lean_object* v___x_1239_; 
lean_dec(v___y_1232_);
lean_dec_ref(v___x_1231_);
lean_dec(v___y_1217_);
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
v___x_1237_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1185_ == 0)
{
v___x_1239_ = v___x_1184_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_fst_1181_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_snd_1182_);
v___x_1239_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
lean_object* v___x_1241_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1239_);
v___x_1241_ = v___x_1179_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v_fst_1177_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v___x_1239_);
v___x_1241_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
lean_object* v___x_1243_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1241_);
v___x_1243_ = v___x_1175_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_fst_1173_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v___x_1241_);
v___x_1243_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
lean_object* v___x_1245_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v___x_1243_);
v___x_1245_ = v___x_1171_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_fst_1169_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v___x_1243_);
v___x_1245_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
lean_object* v___x_1247_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 1, v___x_1245_);
lean_ctor_set(v___x_1164_, 0, v___x_1237_);
v___x_1247_ = v___x_1164_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1237_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v___x_1245_);
v___x_1247_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
uint8_t v_tag_1248_; 
v_tag_1248_ = 0;
struct lean_results_1 _res = {v___x_1247_, v_tag_1248_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; uint8_t v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1269_; 
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
v___x_1254_ = l_Lean_Expr_appArg_x21(v___y_1232_);
lean_dec(v___y_1232_);
v___x_1255_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__4));
v___x_1256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___y_1217_);
lean_ctor_set(v___x_1256_, 1, v___x_1186_);
lean_inc_ref(v___x_1256_);
v___x_1257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___y_1215_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
v___x_1258_ = l_Lean_mkConst(v___x_1255_, v___x_1257_);
v___x_1259_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__6));
v___x_1260_ = 0;
lean_inc_ref_n(v_body_1192_, 2);
lean_inc_ref(v_binderType_1191_);
v___x_1261_ = l_Lean_Expr_lam___override(v___x_1259_, v_binderType_1191_, v_body_1192_, v___x_1260_);
lean_inc_n(v_a_1188_, 3);
lean_inc(v_fst_1177_);
lean_inc(v_fst_1173_);
v___x_1262_ = l_Lean_mkApp6(v___x_1258_, v_binderType_1191_, v___x_1261_, v_fst_1173_, v_fst_1177_, v_fst_1169_, v_a_1188_);
v___x_1263_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3));
v___x_1264_ = l_Lean_mkConst(v___x_1263_, v___x_1256_);
v___x_1265_ = l_Lean_Expr_app___override(v_fst_1173_, v_a_1188_);
v___x_1266_ = l_Lean_Expr_app___override(v_fst_1177_, v_a_1188_);
lean_inc_ref(v___x_1254_);
lean_inc_ref(v___x_1265_);
v___x_1267_ = l_Lean_mkApp6(v___x_1264_, v_body_1192_, v___x_1265_, v___x_1266_, v___x_1254_, v___x_1262_, v___x_1231_);
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 1, v_body_1214_);
lean_ctor_set(v___x_1184_, 0, v_body_1192_);
v___x_1269_ = v___x_1184_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_body_1192_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v_body_1214_);
v___x_1269_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
lean_object* v___x_1271_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1269_);
lean_ctor_set(v___x_1179_, 0, v___x_1254_);
v___x_1271_ = v___x_1179_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v___x_1269_);
v___x_1271_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1273_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1271_);
lean_ctor_set(v___x_1175_, 0, v___x_1265_);
v___x_1273_ = v___x_1175_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1265_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v___x_1271_);
v___x_1273_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1275_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v___x_1273_);
lean_ctor_set(v___x_1171_, 0, v___x_1267_);
v___x_1275_ = v___x_1171_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1267_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v___x_1273_);
v___x_1275_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
lean_object* v___x_1277_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 1, v___x_1275_);
lean_ctor_set(v___x_1164_, 0, v___x_1187_);
v___x_1277_ = v___x_1164_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v___x_1187_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
size_t v___x_1278_; size_t v___x_1279_; 
v___x_1278_ = ((size_t)1ULL);
v___x_1279_ = lean_usize_add(v_i_1151_, v___x_1278_);
v_i_1151_ = v___x_1279_;
v_b_1152_ = v___x_1277_;
goto _start;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1287_; 
lean_dec_ref(v___x_1231_);
lean_dec(v___y_1217_);
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1287_ = 1;
struct lean_results_1 _res = {v___y_1232_, v_tag_1287_};
return _res;
}
}
else
{
uint8_t v_tag_1288_; 
lean_dec(v___y_1221_);
lean_dec(v___y_1217_);
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1288_ = 1;
struct lean_results_1 _res = {v___y_1225_, v_tag_1288_};
return _res;
}
}
else
{
uint8_t v_tag_1289_; 
lean_dec(v___y_1221_);
lean_dec(v___y_1217_);
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___y_1223_, v_tag_1289_};
return _res;
}
}
else
{
uint8_t v_tag_1290_; 
lean_dec(v___y_1217_);
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1221_, v_tag_1290_};
return _res;
}
}
else
{
uint8_t v_tag_1291_; 
lean_dec(v___y_1217_);
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1291_ = 1;
struct lean_results_1 _res = {v___y_1219_, v_tag_1291_};
return _res;
}
}
else
{
uint8_t v_tag_1292_; 
lean_dec(v___y_1215_);
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___y_1217_, v_tag_1292_};
return _res;
}
}
else
{
uint8_t v_tag_1293_; 
lean_dec_ref(v_body_1214_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1293_};
return _res;
}
}
else
{
lean_object* v___x_1294_; lean_object* v___x_1296_; 
lean_dec_ref(v___x_1213_);
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
v___x_1294_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1185_ == 0)
{
v___x_1296_ = v___x_1184_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_fst_1181_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v_snd_1182_);
v___x_1296_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
lean_object* v___x_1298_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1296_);
v___x_1298_ = v___x_1179_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v_fst_1177_);
lean_ctor_set(v_reuseFailAlloc_1309_, 1, v___x_1296_);
v___x_1298_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
lean_object* v___x_1300_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1298_);
v___x_1300_ = v___x_1175_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_fst_1173_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v___x_1298_);
v___x_1300_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
lean_object* v___x_1302_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v___x_1300_);
v___x_1302_ = v___x_1171_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_fst_1169_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v___x_1300_);
v___x_1302_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
lean_object* v___x_1304_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 1, v___x_1302_);
lean_ctor_set(v___x_1164_, 0, v___x_1294_);
v___x_1304_ = v___x_1164_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1294_);
lean_ctor_set(v_reuseFailAlloc_1306_, 1, v___x_1302_);
v___x_1304_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
uint8_t v_tag_1305_; 
v_tag_1305_ = 0;
struct lean_results_1 _res = {v___x_1304_, v_tag_1305_};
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
lean_object* v___x_1311_; lean_object* v___x_1313_; 
lean_dec_ref(v_body_1192_);
lean_dec_ref(v_binderType_1191_);
v___x_1311_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1185_ == 0)
{
v___x_1313_ = v___x_1184_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_fst_1181_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v_snd_1182_);
v___x_1313_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1315_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1313_);
v___x_1315_ = v___x_1179_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_fst_1177_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v___x_1313_);
v___x_1315_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
lean_object* v___x_1317_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1315_);
v___x_1317_ = v___x_1175_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_fst_1173_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v___x_1315_);
v___x_1317_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1319_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v___x_1317_);
v___x_1319_ = v___x_1171_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_fst_1169_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v___x_1317_);
v___x_1319_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1321_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 1, v___x_1319_);
lean_ctor_set(v___x_1164_, 0, v___x_1311_);
v___x_1321_ = v___x_1164_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v___x_1319_);
v___x_1321_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
uint8_t v_tag_1322_; 
v_tag_1322_ = 0;
struct lean_results_1 _res = {v___x_1321_, v_tag_1322_};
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
lean_object* v___x_1328_; lean_object* v___x_1330_; 
lean_dec(v___y_1189_);
v___x_1328_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1185_ == 0)
{
v___x_1330_ = v___x_1184_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_fst_1181_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v_snd_1182_);
v___x_1330_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v___x_1332_; 
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1330_);
v___x_1332_ = v___x_1179_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_fst_1177_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v___x_1330_);
v___x_1332_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
lean_object* v___x_1334_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1332_);
v___x_1334_ = v___x_1175_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_fst_1173_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v___x_1332_);
v___x_1334_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
lean_object* v___x_1336_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v___x_1334_);
v___x_1336_ = v___x_1171_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_fst_1169_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v___x_1334_);
v___x_1336_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1338_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 1, v___x_1336_);
lean_ctor_set(v___x_1164_, 0, v___x_1328_);
v___x_1338_ = v___x_1164_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1328_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
uint8_t v_tag_1339_; 
v_tag_1339_ = 0;
struct lean_results_1 _res = {v___x_1338_, v_tag_1339_};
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
uint8_t v_tag_1345_; 
lean_del_object(v___x_1184_);
lean_dec(v_snd_1182_);
lean_dec(v_fst_1181_);
lean_del_object(v___x_1179_);
lean_dec(v_fst_1177_);
lean_del_object(v___x_1175_);
lean_dec(v_fst_1173_);
lean_del_object(v___x_1171_);
lean_dec(v_fst_1169_);
lean_del_object(v___x_1164_);
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1189_, v_tag_1345_};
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___boxed(lean_object* v_as_1355_, lean_object* v_sz_1356_, lean_object* v_i_1357_, lean_object* v_b_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
size_t v_sz_boxed_1366_; size_t v_i_boxed_1367_; lean_object* v_res_1368_; 
v_sz_boxed_1366_ = lean_unbox_usize(v_sz_1356_);
lean_dec(v_sz_1356_);
v_i_boxed_1367_ = lean_unbox_usize(v_i_1357_);
lean_dec(v_i_1357_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0(v_as_1355_, v_sz_boxed_1366_, v_i_boxed_1367_, v_b_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v_res_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1368_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec_ref(v_as_1355_);
return v_res_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f(lean_object* v_goal_1374_, lean_object* v_target_1375_, lean_object* v_pre_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; lean_object* v___y_1390_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1427_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1));
v___x_1428_ = l_Lean_Expr_isAppOf(v_pre_1376_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; uint8_t v_tag_1430_; 
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1429_ = lean_box(0);
v_tag_1430_ = 0;
struct lean_results_1 _res = {v___x_1429_, v_tag_1430_};
return _res;
}
else
{
lean_object* v___x_1431_; lean_object* v___y_1433_; lean_object* v___x_1480_; uint8_t v___x_1481_; 
v___x_1431_ = lean_unsigned_to_nat(2u);
v___x_1480_ = l_Lean_Expr_getAppNumArgs(v_pre_1376_);
v___x_1481_ = lean_nat_dec_lt(v___x_1431_, v___x_1480_);
if (v___x_1481_ == 0)
{
lean_object* v___x_1482_; uint8_t v_tag_1483_; 
lean_dec(v___x_1480_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1482_ = lean_box(0);
v_tag_1483_ = 0;
struct lean_results_1 _res = {v___x_1482_, v_tag_1483_};
return _res;
}
else
{
uint8_t v___x_1484_; 
v___x_1484_ = l_Lean_Expr_isApp(v_pre_1376_);
if (v___x_1484_ == 0)
{
lean_object* v___x_1485_; 
lean_dec(v___x_1480_);
v___x_1485_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_1433_ = v___x_1485_;
goto v___jp_1432_;
}
else
{
lean_object* v___x_1486_; 
v___x_1486_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1480_, v_pre_1376_);
lean_dec(v___x_1480_);
v___y_1433_ = v___x_1486_;
goto v___jp_1432_;
}
}
v___jp_1432_:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; uint8_t v___x_1436_; 
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = lean_array_get_size(v___y_1433_);
v___x_1436_ = lean_nat_dec_lt(v___x_1434_, v___x_1435_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; uint8_t v_tag_1438_; 
lean_dec_ref(v___y_1433_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1437_ = lean_box(0);
v_tag_1438_ = 0;
struct lean_results_1 _res = {v___x_1437_, v_tag_1438_};
return _res;
}
else
{
lean_object* v___x_1439_; uint8_t v___x_1440_; 
v___x_1439_ = lean_unsigned_to_nat(1u);
v___x_1440_ = lean_nat_dec_lt(v___x_1439_, v___x_1435_);
if (v___x_1440_ == 0)
{
lean_object* v___x_1441_; uint8_t v_tag_1442_; 
lean_dec_ref(v___y_1433_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1441_ = lean_box(0);
v_tag_1442_ = 0;
struct lean_results_1 _res = {v___x_1441_, v_tag_1442_};
return _res;
}
else
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v_curApp_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
v___x_1443_ = lean_array_fget(v___y_1433_, v___x_1434_);
v___x_1444_ = lean_array_fget(v___y_1433_, v___x_1439_);
v___x_1445_ = l_Lean_Expr_getAppFn(v_pre_1376_);
v___x_1446_ = l_Array_extract___redArg(v___y_1433_, v___x_1434_, v___x_1431_);
v_curApp_1447_ = l_Lean_mkAppN(v___x_1445_, v___x_1446_);
lean_dec_ref(v___x_1446_);
lean_inc(v___x_1443_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___x_1443_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
if (v___y_1449_ == 0)
{
lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; size_t v_sz_1462_; size_t v___x_1463_; lean_object* v___y_1464_; uint8_t v___y_1465_; 
v___x_1450_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13));
v___x_1451_ = lean_box(0);
v___x_1452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1452_, 0, v___y_1448_);
lean_ctor_set(v___x_1452_, 1, v___x_1451_);
v___x_1453_ = l_Lean_mkConst(v___x_1450_, v___x_1452_);
lean_inc_ref_n(v_curApp_1447_, 2);
lean_inc(v___x_1443_);
v___x_1454_ = l_Lean_mkAppB(v___x_1453_, v___x_1443_, v_curApp_1447_);
v___x_1455_ = l_Array_extract___redArg(v___y_1433_, v___x_1431_, v___x_1435_);
lean_dec_ref(v___y_1433_);
v___x_1456_ = lean_box(0);
v___x_1457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1443_);
lean_ctor_set(v___x_1457_, 1, v___x_1444_);
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v_curApp_1447_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1459_, 0, v_curApp_1447_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v___x_1460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1454_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___x_1461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1456_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v_sz_1462_ = lean_array_size(v___x_1455_);
v___x_1463_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0(v___x_1455_, v_sz_1462_, v___x_1463_, v___x_1461_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
v___y_1464_ = _res.v0;
v___y_1465_ = _res.v1;
}
lean_dec_ref(v___x_1455_);
if (v___y_1465_ == 0)
{
lean_object* v_fst_1466_; 
v_fst_1466_ = lean_ctor_get(v___y_1464_, 0);
if (!lean_is_scalar(v_fst_1466_))
{
lean_object* v_val_1476_; uint8_t v_tag_1477_; 
lean_inc_ref(v_fst_1466_);
lean_dec(v___y_1464_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v_val_1476_ = lean_ctor_get(v_fst_1466_, 0);
lean_inc(v_val_1476_);
lean_dec_ref_known(v_fst_1466_, 1);
v_tag_1477_ = 0;
struct lean_results_1 _res = {v_val_1476_, v_tag_1477_};
return _res;
}
else
{
lean_object* v_snd_1467_; lean_object* v_snd_1468_; lean_object* v_snd_1469_; lean_object* v_fst_1470_; lean_object* v_fst_1471_; uint8_t v___x_1472_; 
v_snd_1467_ = lean_ctor_get(v___y_1464_, 1);
lean_inc(v_snd_1467_);
lean_dec(v___y_1464_);
v_snd_1468_ = lean_ctor_get(v_snd_1467_, 1);
v_snd_1469_ = lean_ctor_get(v_snd_1468_, 1);
lean_inc(v_snd_1469_);
v_fst_1470_ = lean_ctor_get(v_snd_1467_, 0);
lean_inc(v_fst_1470_);
lean_dec(v_snd_1467_);
v_fst_1471_ = lean_ctor_get(v_snd_1469_, 0);
lean_inc(v_fst_1471_);
lean_dec(v_snd_1469_);
v___x_1472_ = l_Lean_Expr_isApp(v_target_1375_);
if (v___x_1472_ == 0)
{
lean_object* v___x_1473_; 
v___x_1473_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_1385_ = v___x_1439_;
v___y_1386_ = v_fst_1470_;
v___y_1387_ = v___x_1451_;
v___y_1388_ = v_fst_1471_;
v___y_1389_ = v___x_1434_;
v___y_1390_ = v___x_1473_;
goto v___jp_1384_;
}
else
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = l_Lean_Expr_getAppNumArgs(v_target_1375_);
v___x_1475_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1474_, v_target_1375_);
lean_dec(v___x_1474_);
v___y_1385_ = v___x_1439_;
v___y_1386_ = v_fst_1470_;
v___y_1387_ = v___x_1451_;
v___y_1388_ = v_fst_1471_;
v___y_1389_ = v___x_1434_;
v___y_1390_ = v___x_1475_;
goto v___jp_1384_;
}
}
}
else
{
uint8_t v_tag_1478_; 
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v___y_1464_, v_tag_1478_};
return _res;
}
}
else
{
uint8_t v_tag_1479_; 
lean_dec_ref(v_curApp_1447_);
lean_dec(v___x_1444_);
lean_dec(v___x_1443_);
lean_dec_ref(v___y_1433_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v_tag_1479_ = 1;
struct lean_results_1 _res = {v___y_1448_, v_tag_1479_};
return _res;
}
}
}
}
}
v___jp_1384_:
{
lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1391_ = lean_array_get_size(v___y_1390_);
v___x_1392_ = lean_nat_dec_lt(v___y_1389_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; uint8_t v_tag_1394_; 
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec(v___y_1386_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1393_ = lean_box(0);
v_tag_1394_ = 0;
struct lean_results_1 _res = {v___x_1393_, v_tag_1394_};
return _res;
}
else
{
uint8_t v___x_1395_; 
v___x_1395_ = lean_nat_dec_lt(v___y_1385_, v___x_1391_);
if (v___x_1395_ == 0)
{
lean_object* v___x_1396_; uint8_t v_tag_1397_; 
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec(v___y_1386_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1396_ = lean_box(0);
v_tag_1397_ = 0;
struct lean_results_1 _res = {v___x_1396_, v_tag_1397_};
return _res;
}
else
{
lean_object* v___x_1398_; uint8_t v___x_1399_; 
v___x_1398_ = lean_unsigned_to_nat(3u);
v___x_1399_ = lean_nat_dec_lt(v___x_1398_, v___x_1391_);
if (v___x_1399_ == 0)
{
lean_object* v___x_1400_; uint8_t v_tag_1401_; 
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec(v___y_1386_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v___x_1400_ = lean_box(0);
v_tag_1401_ = 0;
struct lean_results_1 _res = {v___x_1400_, v_tag_1401_};
return _res;
}
else
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___y_1405_; uint8_t v___y_1406_; 
v___x_1402_ = lean_array_fget(v___y_1390_, v___y_1389_);
v___x_1403_ = lean_array_fget(v___y_1390_, v___y_1385_);
v___x_1404_ = lean_array_fget(v___y_1390_, v___x_1398_);
lean_dec_ref(v___y_1390_);
lean_inc(v___x_1402_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___x_1402_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
v___y_1405_ = _res.v0;
v___y_1406_ = _res.v1;
}
if (v___y_1406_ == 0)
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; uint8_t v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v___x_1407_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__1));
v___x_1408_ = l_Lean_Expr_getAppFn(v_target_1375_);
v___x_1409_ = l_Lean_Expr_bvar___override(v___y_1389_);
lean_inc(v___x_1404_);
lean_inc(v___x_1403_);
lean_inc_n(v___x_1402_, 3);
lean_inc_ref(v___x_1408_);
v___x_1410_ = l_Lean_mkApp4(v___x_1408_, v___x_1402_, v___x_1403_, v___x_1409_, v___x_1404_);
v___x_1411_ = 0;
v___x_1412_ = l_Lean_Expr_lam___override(v___x_1407_, v___x_1402_, v___x_1410_, v___x_1411_);
v___x_1413_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__3));
v___x_1414_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4);
lean_inc(v___y_1387_);
v___x_1415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
lean_ctor_set(v___x_1415_, 1, v___y_1387_);
v___x_1416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___y_1405_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v___x_1417_ = l_Lean_mkConst(v___x_1413_, v___x_1416_);
v___x_1418_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5);
lean_inc(v___y_1388_);
v___x_1419_ = l_Lean_mkApp6(v___x_1417_, v___x_1402_, v___x_1418_, v_pre_1376_, v___y_1388_, v___x_1412_, v___y_1386_);
v___x_1420_ = l_Lean_mkApp4(v___x_1408_, v___x_1402_, v___x_1403_, v___y_1388_, v___x_1404_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_goal_1374_, v___x_1420_, v___x_1419_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
lean_object* v___x_1423_; uint8_t v_tag_1424_; 
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___y_1421_);
v_tag_1424_ = 0;
struct lean_results_1 _res = {v___x_1423_, v_tag_1424_};
return _res;
}
else
{
uint8_t v_tag_1425_; 
v_tag_1425_ = 1;
struct lean_results_1 _res = {v___y_1421_, v_tag_1425_};
return _res;
}
}
else
{
uint8_t v_tag_1426_; 
lean_dec(v___x_1404_);
lean_dec(v___x_1403_);
lean_dec(v___x_1402_);
lean_dec(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec(v___y_1386_);
lean_dec_ref(v_pre_1376_);
lean_dec(v_goal_1374_);
v_tag_1426_ = 1;
struct lean_results_1 _res = {v___y_1405_, v_tag_1426_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___boxed(lean_object* v_goal_1487_, lean_object* v_target_1488_, lean_object* v_pre_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_){
_start:
{
lean_object* v_res_1497_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f(v_goal_1487_, v_target_1488_, v_pre_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v_a_1495_);
lean_dec_ref(v_a_1494_);
lean_dec(v_a_1493_);
lean_dec_ref(v_a_1492_);
lean_dec(v_a_1491_);
lean_dec_ref(v_a_1490_);
lean_dec_ref(v_target_1488_);
return v_res_1497_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0(lean_object* v___x_1505_, lean_object* v_as_1506_, size_t v_sz_1507_, size_t v_i_1508_, lean_object* v_b_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
uint8_t v___x_1517_; 
v___x_1517_ = lean_usize_dec_lt(v_i_1508_, v_sz_1507_);
if (v___x_1517_ == 0)
{
uint8_t v_tag_1518_; 
lean_dec_ref(v___x_1505_);
v_tag_1518_ = 0;
struct lean_results_1 _res = {v_b_1509_, v_tag_1518_};
return _res;
}
else
{
lean_object* v_snd_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1710_; 
v_snd_1519_ = lean_ctor_get(v_b_1509_, 1);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_b_1509_);
if (v_isSharedCheck_1710_ == 0)
{
lean_object* v_unused_1711_; 
v_unused_1711_ = lean_ctor_get(v_b_1509_, 0);
lean_dec(v_unused_1711_);
v___x_1521_ = v_b_1509_;
v_isShared_1522_ = v_isSharedCheck_1710_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_snd_1519_);
lean_dec(v_b_1509_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1710_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v_snd_1523_; lean_object* v_snd_1524_; lean_object* v_snd_1525_; lean_object* v_fst_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1708_; 
v_snd_1523_ = lean_ctor_get(v_snd_1519_, 1);
lean_inc(v_snd_1523_);
v_snd_1524_ = lean_ctor_get(v_snd_1523_, 1);
lean_inc(v_snd_1524_);
v_snd_1525_ = lean_ctor_get(v_snd_1524_, 1);
lean_inc(v_snd_1525_);
v_fst_1526_ = lean_ctor_get(v_snd_1519_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_snd_1519_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; 
v_unused_1709_ = lean_ctor_get(v_snd_1519_, 1);
lean_dec(v_unused_1709_);
v___x_1528_ = v_snd_1519_;
v_isShared_1529_ = v_isSharedCheck_1708_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_fst_1526_);
lean_dec(v_snd_1519_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1708_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v_fst_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1706_; 
v_fst_1530_ = lean_ctor_get(v_snd_1523_, 0);
v_isSharedCheck_1706_ = !lean_is_exclusive(v_snd_1523_);
if (v_isSharedCheck_1706_ == 0)
{
lean_object* v_unused_1707_; 
v_unused_1707_ = lean_ctor_get(v_snd_1523_, 1);
lean_dec(v_unused_1707_);
v___x_1532_ = v_snd_1523_;
v_isShared_1533_ = v_isSharedCheck_1706_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_fst_1530_);
lean_dec(v_snd_1523_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1706_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v_fst_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1704_; 
v_fst_1534_ = lean_ctor_get(v_snd_1524_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v_snd_1524_);
if (v_isSharedCheck_1704_ == 0)
{
lean_object* v_unused_1705_; 
v_unused_1705_ = lean_ctor_get(v_snd_1524_, 1);
lean_dec(v_unused_1705_);
v___x_1536_ = v_snd_1524_;
v_isShared_1537_ = v_isSharedCheck_1704_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_fst_1534_);
lean_dec(v_snd_1524_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1704_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v_fst_1538_; lean_object* v_snd_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1703_; 
v_fst_1538_ = lean_ctor_get(v_snd_1525_, 0);
v_snd_1539_ = lean_ctor_get(v_snd_1525_, 1);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_snd_1525_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1541_ = v_snd_1525_;
v_isShared_1542_ = v_isSharedCheck_1703_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_snd_1539_);
lean_inc(v_fst_1538_);
lean_dec(v_snd_1525_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1703_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v_a_1545_; lean_object* v___y_1546_; uint8_t v___y_1547_; 
v___x_1543_ = lean_box(0);
v___x_1544_ = lean_box(0);
v_a_1545_ = lean_array_uget_borrowed(v_as_1506_, v_i_1508_);
lean_inc(v_fst_1538_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(v_fst_1538_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
if (v___y_1547_ == 0)
{
if (lean_obj_tag(v___y_1546_) == 7)
{
lean_object* v_binderType_1548_; lean_object* v_body_1549_; uint8_t v___x_1550_; 
v_binderType_1548_ = lean_ctor_get(v___y_1546_, 1);
lean_inc_ref(v_binderType_1548_);
v_body_1549_ = lean_ctor_get(v___y_1546_, 2);
lean_inc_ref(v_body_1549_);
lean_dec_ref_known(v___y_1546_, 3);
v___x_1550_ = l_Lean_Expr_hasLooseBVars(v_body_1549_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; uint8_t v___x_1552_; 
v___x_1551_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__1));
v___x_1552_ = l_Lean_Expr_isAppOf(v_snd_1539_, v___x_1551_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1553_; lean_object* v___x_1555_; 
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_dec_ref(v___x_1505_);
v___x_1553_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1542_ == 0)
{
v___x_1555_ = v___x_1541_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v_fst_1538_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v_snd_1539_);
v___x_1555_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
lean_object* v___x_1557_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1555_);
v___x_1557_ = v___x_1536_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_fst_1534_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v___x_1555_);
v___x_1557_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
lean_object* v___x_1559_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v___x_1557_);
v___x_1559_ = v___x_1532_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_fst_1530_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v___x_1557_);
v___x_1559_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
lean_object* v___x_1561_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1559_);
v___x_1561_ = v___x_1528_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_fst_1526_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
lean_object* v___x_1563_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___x_1561_);
lean_ctor_set(v___x_1521_, 0, v___x_1553_);
v___x_1563_ = v___x_1521_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v___x_1553_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v___x_1561_);
v___x_1563_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
uint8_t v_tag_1564_; 
v_tag_1564_ = 0;
struct lean_results_1 _res = {v___x_1563_, v_tag_1564_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1570_; 
v___x_1570_ = l_Lean_Expr_appArg_x21(v_snd_1539_);
if (lean_ptr_tag(v___x_1570_) == 6)
{
lean_object* v_body_1571_; lean_object* v___y_1572_; uint8_t v___y_1573_; 
v_body_1571_ = lean_ctor_get(v___x_1570_, 2);
lean_inc_ref(v_body_1571_);
lean_dec_ref_known(v___x_1570_, 3);
lean_inc_ref(v_binderType_1548_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1548_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1572_ = _res.v0;
v___y_1573_ = _res.v1;
}
if (v___y_1573_ == 0)
{
lean_object* v___y_1574_; uint8_t v___y_1575_; 
lean_inc_ref(v_body_1549_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1549_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1574_ = _res.v0;
v___y_1575_ = _res.v1;
}
if (v___y_1575_ == 0)
{
lean_object* v___y_1576_; uint8_t v___y_1577_; 
lean_inc_ref(v_body_1549_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1549_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1576_ = _res.v0;
v___y_1577_ = _res.v1;
}
if (v___y_1577_ == 0)
{
lean_object* v___y_1578_; uint8_t v___y_1579_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v___y_1576_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
if (v___y_1579_ == 0)
{
lean_object* v___y_1580_; uint8_t v___y_1581_; 
lean_inc_ref(v_binderType_1548_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1548_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
lean_object* v___y_1582_; uint8_t v___y_1583_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v___y_1580_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; 
v___x_1584_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___closed__2));
v___x_1585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___y_1582_);
lean_ctor_set(v___x_1585_, 1, v___x_1543_);
v___x_1586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1586_, 0, v___y_1578_);
lean_ctor_set(v___x_1586_, 1, v___x_1585_);
v___x_1587_ = l_Lean_mkConst(v___x_1584_, v___x_1586_);
lean_inc(v_a_1545_);
lean_inc_ref(v___x_1505_);
lean_inc_ref(v_body_1571_);
lean_inc_ref(v_body_1549_);
lean_inc_ref(v_binderType_1548_);
v___x_1588_ = l_Lean_mkApp5(v___x_1587_, v_binderType_1548_, v_body_1549_, v_body_1571_, v___x_1505_, v_a_1545_);
lean_inc_ref(v___x_1588_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___x_1588_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
if (v___y_1590_ == 0)
{
lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; 
v___x_1591_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_fvarEq_x3f___closed__1));
v___x_1592_ = lean_unsigned_to_nat(3u);
v___x_1593_ = l_Lean_Expr_isAppOfArity(v___y_1589_, v___x_1591_, v___x_1592_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1596_; 
lean_dec(v___y_1589_);
lean_dec_ref(v___x_1588_);
lean_dec(v___y_1574_);
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_dec_ref(v___x_1505_);
v___x_1594_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1542_ == 0)
{
v___x_1596_ = v___x_1541_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_fst_1538_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_snd_1539_);
v___x_1596_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
lean_object* v___x_1598_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1596_);
v___x_1598_ = v___x_1536_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_fst_1534_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v___x_1596_);
v___x_1598_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
lean_object* v___x_1600_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v___x_1598_);
v___x_1600_ = v___x_1532_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_fst_1530_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v___x_1598_);
v___x_1600_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
lean_object* v___x_1602_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1600_);
v___x_1602_ = v___x_1528_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_fst_1526_);
lean_ctor_set(v_reuseFailAlloc_1607_, 1, v___x_1600_);
v___x_1602_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1604_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___x_1602_);
lean_ctor_set(v___x_1521_, 0, v___x_1594_);
v___x_1604_ = v___x_1521_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1594_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
uint8_t v_tag_1605_; 
v_tag_1605_ = 0;
struct lean_results_1 _res = {v___x_1604_, v_tag_1605_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; uint8_t v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1626_; 
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
v___x_1611_ = l_Lean_Expr_appArg_x21(v___y_1589_);
lean_dec(v___y_1589_);
v___x_1612_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__4));
v___x_1613_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1613_, 0, v___y_1574_);
lean_ctor_set(v___x_1613_, 1, v___x_1543_);
lean_inc_ref(v___x_1613_);
v___x_1614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1614_, 0, v___y_1572_);
lean_ctor_set(v___x_1614_, 1, v___x_1613_);
v___x_1615_ = l_Lean_mkConst(v___x_1612_, v___x_1614_);
v___x_1616_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___lam__0___closed__6));
v___x_1617_ = 0;
lean_inc_ref_n(v_body_1549_, 2);
lean_inc_ref(v_binderType_1548_);
v___x_1618_ = l_Lean_Expr_lam___override(v___x_1616_, v_binderType_1548_, v_body_1549_, v___x_1617_);
lean_inc_n(v_a_1545_, 3);
lean_inc(v_fst_1534_);
lean_inc(v_fst_1530_);
v___x_1619_ = l_Lean_mkApp6(v___x_1615_, v_binderType_1548_, v___x_1618_, v_fst_1530_, v_fst_1534_, v_fst_1526_, v_a_1545_);
v___x_1620_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__3));
v___x_1621_ = l_Lean_mkConst(v___x_1620_, v___x_1613_);
v___x_1622_ = l_Lean_Expr_app___override(v_fst_1530_, v_a_1545_);
v___x_1623_ = l_Lean_Expr_app___override(v_fst_1534_, v_a_1545_);
lean_inc_ref(v___x_1611_);
lean_inc_ref(v___x_1622_);
v___x_1624_ = l_Lean_mkApp6(v___x_1621_, v_body_1549_, v___x_1622_, v___x_1623_, v___x_1611_, v___x_1619_, v___x_1588_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 1, v_body_1571_);
lean_ctor_set(v___x_1541_, 0, v_body_1549_);
v___x_1626_ = v___x_1541_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v_body_1549_);
lean_ctor_set(v_reuseFailAlloc_1643_, 1, v_body_1571_);
v___x_1626_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1628_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1626_);
lean_ctor_set(v___x_1536_, 0, v___x_1611_);
v___x_1628_ = v___x_1536_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1611_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
lean_object* v___x_1630_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v___x_1628_);
lean_ctor_set(v___x_1532_, 0, v___x_1622_);
v___x_1630_ = v___x_1532_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1632_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1630_);
lean_ctor_set(v___x_1528_, 0, v___x_1624_);
v___x_1632_ = v___x_1528_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1624_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v___x_1630_);
v___x_1632_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1634_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___x_1632_);
lean_ctor_set(v___x_1521_, 0, v___x_1544_);
v___x_1634_ = v___x_1521_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1544_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v___x_1632_);
v___x_1634_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
size_t v___x_1635_; size_t v___x_1636_; 
v___x_1635_ = ((size_t)1ULL);
v___x_1636_ = lean_usize_add(v_i_1508_, v___x_1635_);
v_i_1508_ = v___x_1636_;
v_b_1509_ = v___x_1634_;
goto _start;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1644_; 
lean_dec_ref(v___x_1588_);
lean_dec(v___y_1574_);
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1644_ = 1;
struct lean_results_1 _res = {v___y_1589_, v_tag_1644_};
return _res;
}
}
else
{
uint8_t v_tag_1645_; 
lean_dec(v___y_1578_);
lean_dec(v___y_1574_);
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1645_ = 1;
struct lean_results_1 _res = {v___y_1582_, v_tag_1645_};
return _res;
}
}
else
{
uint8_t v_tag_1646_; 
lean_dec(v___y_1578_);
lean_dec(v___y_1574_);
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1646_ = 1;
struct lean_results_1 _res = {v___y_1580_, v_tag_1646_};
return _res;
}
}
else
{
uint8_t v_tag_1647_; 
lean_dec(v___y_1574_);
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1647_ = 1;
struct lean_results_1 _res = {v___y_1578_, v_tag_1647_};
return _res;
}
}
else
{
uint8_t v_tag_1648_; 
lean_dec(v___y_1574_);
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1648_ = 1;
struct lean_results_1 _res = {v___y_1576_, v_tag_1648_};
return _res;
}
}
else
{
uint8_t v_tag_1649_; 
lean_dec(v___y_1572_);
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1649_ = 1;
struct lean_results_1 _res = {v___y_1574_, v_tag_1649_};
return _res;
}
}
else
{
uint8_t v_tag_1650_; 
lean_dec_ref(v_body_1571_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1650_ = 1;
struct lean_results_1 _res = {v___y_1572_, v_tag_1650_};
return _res;
}
}
else
{
lean_object* v___x_1651_; lean_object* v___x_1653_; 
lean_dec_ref(v___x_1570_);
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_dec_ref(v___x_1505_);
v___x_1651_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1542_ == 0)
{
v___x_1653_ = v___x_1541_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_fst_1538_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v_snd_1539_);
v___x_1653_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___x_1655_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1653_);
v___x_1655_ = v___x_1536_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_fst_1534_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
lean_object* v___x_1657_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v___x_1655_);
v___x_1657_ = v___x_1532_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_fst_1530_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1659_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1657_);
v___x_1659_ = v___x_1528_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_fst_1526_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v___x_1657_);
v___x_1659_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___x_1659_);
lean_ctor_set(v___x_1521_, 0, v___x_1651_);
v___x_1661_ = v___x_1521_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1651_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v___x_1659_);
v___x_1661_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
uint8_t v_tag_1662_; 
v_tag_1662_ = 0;
struct lean_results_1 _res = {v___x_1661_, v_tag_1662_};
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
lean_object* v___x_1668_; lean_object* v___x_1670_; 
lean_dec_ref(v_body_1549_);
lean_dec_ref(v_binderType_1548_);
lean_dec_ref(v___x_1505_);
v___x_1668_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1542_ == 0)
{
v___x_1670_ = v___x_1541_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v_fst_1538_);
lean_ctor_set(v_reuseFailAlloc_1684_, 1, v_snd_1539_);
v___x_1670_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
lean_object* v___x_1672_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1670_);
v___x_1672_ = v___x_1536_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_fst_1534_);
lean_ctor_set(v_reuseFailAlloc_1683_, 1, v___x_1670_);
v___x_1672_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
lean_object* v___x_1674_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v___x_1672_);
v___x_1674_ = v___x_1532_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v_fst_1530_);
lean_ctor_set(v_reuseFailAlloc_1682_, 1, v___x_1672_);
v___x_1674_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
lean_object* v___x_1676_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1674_);
v___x_1676_ = v___x_1528_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_fst_1526_);
lean_ctor_set(v_reuseFailAlloc_1681_, 1, v___x_1674_);
v___x_1676_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
lean_object* v___x_1678_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___x_1676_);
lean_ctor_set(v___x_1521_, 0, v___x_1668_);
v___x_1678_ = v___x_1521_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v___x_1676_);
v___x_1678_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
uint8_t v_tag_1679_; 
v_tag_1679_ = 0;
struct lean_results_1 _res = {v___x_1678_, v_tag_1679_};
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
lean_object* v___x_1685_; lean_object* v___x_1687_; 
lean_dec(v___y_1546_);
lean_dec_ref(v___x_1505_);
v___x_1685_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f_spec__0___closed__0));
if (v_isShared_1542_ == 0)
{
v___x_1687_ = v___x_1541_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_fst_1538_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_snd_1539_);
v___x_1687_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1689_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1687_);
v___x_1689_ = v___x_1536_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v_fst_1534_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v___x_1689_);
v___x_1691_ = v___x_1532_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v_fst_1530_);
lean_ctor_set(v_reuseFailAlloc_1699_, 1, v___x_1689_);
v___x_1691_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
lean_object* v___x_1693_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 1, v___x_1691_);
v___x_1693_ = v___x_1528_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_fst_1526_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v___x_1691_);
v___x_1693_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v___x_1695_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___x_1693_);
lean_ctor_set(v___x_1521_, 0, v___x_1685_);
v___x_1695_ = v___x_1521_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v___x_1693_);
v___x_1695_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
uint8_t v_tag_1696_; 
v_tag_1696_ = 0;
struct lean_results_1 _res = {v___x_1695_, v_tag_1696_};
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
uint8_t v_tag_1702_; 
lean_del_object(v___x_1541_);
lean_dec(v_snd_1539_);
lean_dec(v_fst_1538_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1534_);
lean_del_object(v___x_1532_);
lean_dec(v_fst_1530_);
lean_del_object(v___x_1528_);
lean_dec(v_fst_1526_);
lean_del_object(v___x_1521_);
lean_dec_ref(v___x_1505_);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v___y_1546_, v_tag_1702_};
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0___boxed(lean_object* v___x_1712_, lean_object* v_as_1713_, lean_object* v_sz_1714_, lean_object* v_i_1715_, lean_object* v_b_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_){
_start:
{
size_t v_sz_boxed_1724_; size_t v_i_boxed_1725_; lean_object* v_res_1726_; 
v_sz_boxed_1724_ = lean_unbox_usize(v_sz_1714_);
lean_dec(v_sz_1714_);
v_i_boxed_1725_ = lean_unbox_usize(v_i_1715_);
lean_dec(v_i_1715_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0(v___x_1712_, v_as_1713_, v_sz_boxed_1724_, v_i_boxed_1725_, v_b_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec_ref(v_as_1713_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f(lean_object* v_goal_1733_, lean_object* v_target_1734_, lean_object* v_pre_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_){
_start:
{
lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___y_1746_; lean_object* v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1787_; lean_object* v___y_1788_; lean_object* v___y_1789_; lean_object* v___y_1837_; lean_object* v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___closed__1));
v___x_1853_ = l_Lean_Expr_isAppOf(v_pre_1735_, v___x_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; uint8_t v_tag_1855_; 
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1854_ = lean_box(0);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
else
{
uint8_t v___x_1856_; 
v___x_1856_ = l_Lean_Expr_isApp(v_pre_1735_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; 
v___x_1857_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_1837_ = v___x_1857_;
goto v___jp_1836_;
}
else
{
lean_object* v___x_1858_; lean_object* v___x_1859_; 
v___x_1858_ = l_Lean_Expr_getAppNumArgs(v_pre_1735_);
v___x_1859_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1858_, v_pre_1735_);
lean_dec(v___x_1858_);
v___y_1837_ = v___x_1859_;
goto v___jp_1836_;
}
}
v___jp_1743_:
{
lean_object* v___x_1751_; uint8_t v___x_1752_; 
v___x_1751_ = lean_array_get_size(v___y_1750_);
v___x_1752_ = lean_nat_dec_lt(v___y_1747_, v___x_1751_);
if (v___x_1752_ == 0)
{
lean_object* v___x_1753_; uint8_t v_tag_1754_; 
lean_dec_ref(v___y_1750_);
lean_dec(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1753_ = lean_box(0);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
else
{
uint8_t v___x_1755_; 
v___x_1755_ = lean_nat_dec_lt(v___y_1748_, v___x_1751_);
if (v___x_1755_ == 0)
{
lean_object* v___x_1756_; uint8_t v_tag_1757_; 
lean_dec_ref(v___y_1750_);
lean_dec(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1756_ = lean_box(0);
v_tag_1757_ = 0;
struct lean_results_1 _res = {v___x_1756_, v_tag_1757_};
return _res;
}
else
{
uint8_t v___x_1758_; 
v___x_1758_ = lean_nat_dec_lt(v___y_1746_, v___x_1751_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; uint8_t v_tag_1760_; 
lean_dec_ref(v___y_1750_);
lean_dec(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1759_ = lean_box(0);
v_tag_1760_ = 0;
struct lean_results_1 _res = {v___x_1759_, v_tag_1760_};
return _res;
}
else
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___y_1764_; uint8_t v___y_1765_; 
v___x_1761_ = lean_array_fget(v___y_1750_, v___y_1747_);
v___x_1762_ = lean_array_fget(v___y_1750_, v___y_1748_);
v___x_1763_ = lean_array_fget(v___y_1750_, v___y_1746_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1750_);
lean_inc(v___x_1761_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___x_1761_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_);
v___y_1764_ = _res.v0;
v___y_1765_ = _res.v1;
}
if (v___y_1765_ == 0)
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___y_1780_; uint8_t v___y_1781_; 
v___x_1766_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__1));
v___x_1767_ = l_Lean_Expr_getAppFn(v_target_1734_);
v___x_1768_ = l_Lean_Expr_bvar___override(v___y_1747_);
lean_inc(v___x_1763_);
lean_inc(v___x_1762_);
lean_inc_n(v___x_1761_, 3);
lean_inc_ref(v___x_1767_);
v___x_1769_ = l_Lean_mkApp4(v___x_1767_, v___x_1761_, v___x_1762_, v___x_1768_, v___x_1763_);
v___x_1770_ = 0;
v___x_1771_ = l_Lean_Expr_lam___override(v___x_1766_, v___x_1761_, v___x_1769_, v___x_1770_);
v___x_1772_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__3));
v___x_1773_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__4);
lean_inc(v___y_1749_);
v___x_1774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1773_);
lean_ctor_set(v___x_1774_, 1, v___y_1749_);
v___x_1775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___y_1764_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = l_Lean_mkConst(v___x_1772_, v___x_1775_);
v___x_1777_ = lean_obj_once(&l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5, &l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5_once, _init_l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__5);
lean_inc(v___y_1745_);
v___x_1778_ = l_Lean_mkApp6(v___x_1776_, v___x_1761_, v___x_1777_, v_pre_1735_, v___y_1745_, v___x_1771_, v___y_1744_);
v___x_1779_ = l_Lean_mkApp4(v___x_1767_, v___x_1761_, v___x_1762_, v___y_1745_, v___x_1763_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_goal_1733_, v___x_1779_, v___x_1778_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
if (v___y_1781_ == 0)
{
lean_object* v___x_1782_; uint8_t v_tag_1783_; 
v___x_1782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1782_, 0, v___y_1780_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
else
{
uint8_t v_tag_1784_; 
v_tag_1784_ = 1;
struct lean_results_1 _res = {v___y_1780_, v_tag_1784_};
return _res;
}
}
else
{
uint8_t v_tag_1785_; 
lean_dec(v___x_1763_);
lean_dec(v___x_1762_);
lean_dec(v___x_1761_);
lean_dec(v___y_1747_);
lean_dec(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v_tag_1785_ = 1;
struct lean_results_1 _res = {v___y_1764_, v_tag_1785_};
return _res;
}
}
}
}
}
v___jp_1786_:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; uint8_t v___x_1792_; 
v___x_1790_ = lean_unsigned_to_nat(0u);
v___x_1791_ = lean_array_get_size(v___y_1789_);
v___x_1792_ = lean_nat_dec_lt(v___x_1790_, v___x_1791_);
if (v___x_1792_ == 0)
{
lean_object* v___x_1793_; uint8_t v_tag_1794_; 
lean_dec_ref(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1793_ = lean_box(0);
v_tag_1794_ = 0;
struct lean_results_1 _res = {v___x_1793_, v_tag_1794_};
return _res;
}
else
{
lean_object* v___x_1795_; uint8_t v___x_1796_; 
v___x_1795_ = lean_unsigned_to_nat(1u);
v___x_1796_ = lean_nat_dec_lt(v___x_1795_, v___x_1791_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; uint8_t v_tag_1798_; 
lean_dec_ref(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1797_ = lean_box(0);
v_tag_1798_ = 0;
struct lean_results_1 _res = {v___x_1797_, v_tag_1798_};
return _res;
}
else
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v_curApp_1803_; lean_object* v___y_1804_; uint8_t v___y_1805_; 
v___x_1799_ = lean_array_fget(v___y_1789_, v___x_1790_);
v___x_1800_ = lean_array_fget(v___y_1789_, v___x_1795_);
v___x_1801_ = l_Lean_Expr_getAppFn(v_pre_1735_);
lean_inc(v___y_1787_);
v___x_1802_ = l_Array_extract___redArg(v___y_1789_, v___x_1790_, v___y_1787_);
v_curApp_1803_ = l_Lean_mkAppN(v___x_1801_, v___x_1802_);
lean_dec_ref(v___x_1802_);
lean_inc(v___x_1799_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___x_1799_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_);
v___y_1804_ = _res.v0;
v___y_1805_ = _res.v1;
}
if (v___y_1805_ == 0)
{
lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; size_t v_sz_1818_; size_t v___x_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
v___x_1806_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_reducePointwiseAppliedPre_x3f___closed__13));
v___x_1807_ = lean_box(0);
v___x_1808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1808_, 0, v___y_1804_);
lean_ctor_set(v___x_1808_, 1, v___x_1807_);
v___x_1809_ = l_Lean_mkConst(v___x_1806_, v___x_1808_);
lean_inc_ref_n(v_curApp_1803_, 2);
lean_inc(v___x_1799_);
v___x_1810_ = l_Lean_mkAppB(v___x_1809_, v___x_1799_, v_curApp_1803_);
lean_inc(v___y_1787_);
v___x_1811_ = l_Array_extract___redArg(v___y_1789_, v___y_1787_, v___x_1791_);
lean_dec_ref(v___y_1789_);
v___x_1812_ = lean_box(0);
v___x_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1799_);
lean_ctor_set(v___x_1813_, 1, v___x_1800_);
v___x_1814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1814_, 0, v_curApp_1803_);
lean_ctor_set(v___x_1814_, 1, v___x_1813_);
v___x_1815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1815_, 0, v_curApp_1803_);
lean_ctor_set(v___x_1815_, 1, v___x_1814_);
v___x_1816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1810_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
v___x_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1812_);
lean_ctor_set(v___x_1817_, 1, v___x_1816_);
v_sz_1818_ = lean_array_size(v___x_1811_);
v___x_1819_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f_spec__0(v___y_1788_, v___x_1811_, v_sz_1818_, v___x_1819_, v___x_1817_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
lean_dec_ref(v___x_1811_);
if (v___y_1821_ == 0)
{
lean_object* v_fst_1822_; 
v_fst_1822_ = lean_ctor_get(v___y_1820_, 0);
if (!lean_is_scalar(v_fst_1822_))
{
lean_object* v_val_1832_; uint8_t v_tag_1833_; 
lean_inc_ref(v_fst_1822_);
lean_dec(v___y_1820_);
lean_dec(v___y_1787_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v_val_1832_ = lean_ctor_get(v_fst_1822_, 0);
lean_inc(v_val_1832_);
lean_dec_ref_known(v_fst_1822_, 1);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v_val_1832_, v_tag_1833_};
return _res;
}
else
{
lean_object* v_snd_1823_; lean_object* v_snd_1824_; lean_object* v_snd_1825_; lean_object* v_fst_1826_; lean_object* v_fst_1827_; uint8_t v___x_1828_; 
v_snd_1823_ = lean_ctor_get(v___y_1820_, 1);
lean_inc(v_snd_1823_);
lean_dec(v___y_1820_);
v_snd_1824_ = lean_ctor_get(v_snd_1823_, 1);
v_snd_1825_ = lean_ctor_get(v_snd_1824_, 1);
lean_inc(v_snd_1825_);
v_fst_1826_ = lean_ctor_get(v_snd_1823_, 0);
lean_inc(v_fst_1826_);
lean_dec(v_snd_1823_);
v_fst_1827_ = lean_ctor_get(v_snd_1825_, 0);
lean_inc(v_fst_1827_);
lean_dec(v_snd_1825_);
v___x_1828_ = l_Lean_Expr_isApp(v_target_1734_);
if (v___x_1828_ == 0)
{
lean_object* v___x_1829_; 
v___x_1829_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_1744_ = v_fst_1826_;
v___y_1745_ = v_fst_1827_;
v___y_1746_ = v___y_1787_;
v___y_1747_ = v___x_1790_;
v___y_1748_ = v___x_1795_;
v___y_1749_ = v___x_1807_;
v___y_1750_ = v___x_1829_;
goto v___jp_1743_;
}
else
{
lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1830_ = l_Lean_Expr_getAppNumArgs(v_target_1734_);
v___x_1831_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1830_, v_target_1734_);
lean_dec(v___x_1830_);
v___y_1744_ = v_fst_1826_;
v___y_1745_ = v_fst_1827_;
v___y_1746_ = v___y_1787_;
v___y_1747_ = v___x_1790_;
v___y_1748_ = v___x_1795_;
v___y_1749_ = v___x_1807_;
v___y_1750_ = v___x_1831_;
goto v___jp_1743_;
}
}
}
else
{
uint8_t v_tag_1834_; 
lean_dec(v___y_1787_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v_tag_1834_ = 1;
struct lean_results_1 _res = {v___y_1820_, v_tag_1834_};
return _res;
}
}
else
{
uint8_t v_tag_1835_; 
lean_dec_ref(v_curApp_1803_);
lean_dec(v___x_1800_);
lean_dec(v___x_1799_);
lean_dec_ref(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v_tag_1835_ = 1;
struct lean_results_1 _res = {v___y_1804_, v_tag_1835_};
return _res;
}
}
}
}
v___jp_1836_:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v___x_1838_ = lean_unsigned_to_nat(2u);
v___x_1839_ = lean_array_get_size(v___y_1837_);
v___x_1840_ = lean_nat_dec_lt(v___x_1838_, v___x_1839_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; uint8_t v_tag_1842_; 
lean_dec_ref(v___y_1837_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1841_ = lean_box(0);
v_tag_1842_ = 0;
struct lean_results_1 _res = {v___x_1841_, v_tag_1842_};
return _res;
}
else
{
lean_object* v___x_1843_; lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1843_ = lean_unsigned_to_nat(3u);
v___x_1844_ = l_Lean_Expr_getAppNumArgs(v_pre_1735_);
v___x_1845_ = lean_nat_dec_lt(v___x_1843_, v___x_1844_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; uint8_t v_tag_1847_; 
lean_dec(v___x_1844_);
lean_dec_ref(v___y_1837_);
lean_dec_ref(v_pre_1735_);
lean_dec(v_goal_1733_);
v___x_1846_ = lean_box(0);
v_tag_1847_ = 0;
struct lean_results_1 _res = {v___x_1846_, v_tag_1847_};
return _res;
}
else
{
lean_object* v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = lean_array_fget(v___y_1837_, v___x_1838_);
lean_dec_ref(v___y_1837_);
v___x_1849_ = l_Lean_Expr_isApp(v_pre_1735_);
if (v___x_1849_ == 0)
{
lean_object* v___x_1850_; 
lean_dec(v___x_1844_);
v___x_1850_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Entails_0__Lean_Elab_Tactic_VCGen_refoldHimpUpperAdjoint_x3f___closed__10));
v___y_1787_ = v___x_1843_;
v___y_1788_ = v___x_1848_;
v___y_1789_ = v___x_1850_;
goto v___jp_1786_;
}
else
{
lean_object* v___x_1851_; 
v___x_1851_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1844_, v_pre_1735_);
lean_dec(v___x_1844_);
v___y_1787_ = v___x_1843_;
v___y_1788_ = v___x_1848_;
v___y_1789_ = v___x_1851_;
goto v___jp_1786_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f___boxed(lean_object* v_goal_1860_, lean_object* v_target_1861_, lean_object* v_pre_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_){
_start:
{
lean_object* v_res_1870_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceOfPropAppliedPre_x3f(v_goal_1860_, v_target_1861_, v_pre_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_);
v_res_1870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1870_, 0, _res.v0);
}
lean_dec(v_a_1868_);
lean_dec_ref(v_a_1867_);
lean_dec(v_a_1866_);
lean_dec_ref(v_a_1865_);
lean_dec(v_a_1864_);
lean_dec_ref(v_a_1863_);
lean_dec_ref(v_target_1861_);
return v_res_1870_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__1(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__0));
v___x_1873_ = l_Lean_stringToMessageData(v___x_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(lean_object* v_goal_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_){
_start:
{
lean_object* v___y_1891_; lean_object* v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1894_; lean_object* v___y_1900_; uint8_t v___y_1901_; 
lean_inc(v_goal_1881_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_1881_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
v___y_1900_ = _res.v0;
v___y_1901_ = _res.v1;
}
if (v___y_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v___x_1902_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__4));
v___x_1903_ = lean_unsigned_to_nat(4u);
v___x_1904_ = l_Lean_Expr_isAppOfArity(v___y_1900_, v___x_1902_, v___x_1903_);
if (v___x_1904_ == 0)
{
uint8_t v_tag_1905_; 
lean_dec(v___y_1900_);
v_tag_1905_ = 0;
struct lean_results_1 _res = {v_goal_1881_, v_tag_1905_};
return _res;
}
else
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1906_ = l_Lean_Expr_appFn_x21(v___y_1900_);
lean_dec(v___y_1900_);
v___x_1907_ = l_Lean_Expr_appFn_x21(v___x_1906_);
v___x_1908_ = l_Lean_Expr_appFn_x21(v___x_1907_);
lean_dec_ref(v___x_1907_);
v___x_1909_ = l_Lean_Expr_appArg_x21(v___x_1908_);
lean_dec_ref(v___x_1908_);
if (lean_ptr_tag(v___x_1909_) == 3)
{
lean_object* v_u_1910_; 
v_u_1910_ = lean_ctor_get(v___x_1909_, 0);
lean_inc(v_u_1910_);
lean_dec_ref_known(v___x_1909_, 1);
if (lean_obj_tag(v_u_1910_) == 0)
{
lean_object* v___x_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
v___x_1911_ = l_Lean_Expr_appArg_x21(v___x_1906_);
lean_dec_ref(v___x_1906_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(v___x_1911_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
if (v___y_1913_ == 0)
{
lean_object* v___x_1914_; uint8_t v___x_1915_; 
v___x_1914_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_reduceTopAppliedPre_x3f___closed__1));
v___x_1915_ = l_Lean_Expr_isAppOf(v___y_1912_, v___x_1914_);
lean_dec(v___y_1912_);
if (v___x_1915_ == 0)
{
uint8_t v_tag_1916_; 
v_tag_1916_ = 0;
struct lean_results_1 _res = {v_goal_1881_, v_tag_1916_};
return _res;
}
else
{
lean_object* v_backwardRules_1917_; lean_object* v_elimPre_1918_; lean_object* v___y_1919_; uint8_t v___y_1920_; 
v_backwardRules_1917_ = lean_ctor_get(v_a_1882_, 0);
v_elimPre_1918_ = lean_ctor_get(v_backwardRules_1917_, 7);
lean_inc_ref(v_elimPre_1918_);
lean_inc(v_goal_1881_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply(v_goal_1881_, v_elimPre_1918_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
v___y_1919_ = _res.v0;
v___y_1920_ = _res.v1;
}
if (v___y_1920_ == 0)
{
if (lean_obj_tag(v___y_1919_) == 1)
{
lean_object* v_mvarIds_1921_; 
v_mvarIds_1921_ = lean_ctor_get(v___y_1919_, 0);
lean_inc(v_mvarIds_1921_);
lean_dec_ref_known(v___y_1919_, 1);
if (lean_obj_tag(v_mvarIds_1921_) == 1)
{
lean_object* v_tail_1922_; 
v_tail_1922_ = lean_ctor_get(v_mvarIds_1921_, 1);
if (lean_obj_tag(v_tail_1922_) == 0)
{
lean_object* v_head_1923_; uint8_t v_tag_1924_; 
lean_dec(v_goal_1881_);
v_head_1923_ = lean_ctor_get(v_mvarIds_1921_, 0);
lean_inc(v_head_1923_);
lean_dec_ref_known(v_mvarIds_1921_, 2);
v_tag_1924_ = 0;
struct lean_results_1 _res = {v_head_1923_, v_tag_1924_};
return _res;
}
else
{
lean_dec_ref_known(v_mvarIds_1921_, 2);
v___y_1891_ = v_a_1885_;
v___y_1892_ = v_a_1886_;
v___y_1893_ = v_a_1887_;
v___y_1894_ = v_a_1888_;
goto v___jp_1890_;
}
}
else
{
lean_dec(v_mvarIds_1921_);
v___y_1891_ = v_a_1885_;
v___y_1892_ = v_a_1886_;
v___y_1893_ = v_a_1887_;
v___y_1894_ = v_a_1888_;
goto v___jp_1890_;
}
}
else
{
lean_dec(v___y_1919_);
v___y_1891_ = v_a_1885_;
v___y_1892_ = v_a_1886_;
v___y_1893_ = v_a_1887_;
v___y_1894_ = v_a_1888_;
goto v___jp_1890_;
}
}
else
{
uint8_t v_tag_1925_; 
lean_dec(v_goal_1881_);
v_tag_1925_ = 1;
struct lean_results_1 _res = {v___y_1919_, v_tag_1925_};
return _res;
}
}
}
else
{
uint8_t v_tag_1926_; 
lean_dec(v_goal_1881_);
v_tag_1926_ = 1;
struct lean_results_1 _res = {v___y_1912_, v_tag_1926_};
return _res;
}
}
else
{
uint8_t v_tag_1927_; 
lean_dec(v_u_1910_);
lean_dec_ref(v___x_1906_);
v_tag_1927_ = 0;
struct lean_results_1 _res = {v_goal_1881_, v_tag_1927_};
return _res;
}
}
else
{
uint8_t v_tag_1928_; 
lean_dec_ref(v___x_1909_);
lean_dec_ref(v___x_1906_);
v_tag_1928_ = 0;
struct lean_results_1 _res = {v_goal_1881_, v_tag_1928_};
return _res;
}
}
}
else
{
uint8_t v_tag_1929_; 
lean_dec(v_goal_1881_);
v_tag_1929_ = 1;
struct lean_results_1 _res = {v___y_1900_, v_tag_1929_};
return _res;
}
v___jp_1890_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; 
v___x_1895_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__1, &l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___closed__1);
v___x_1896_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1896_, 0, v_goal_1881_);
v___x_1897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1897_, 0, v___x_1895_);
lean_ctor_set(v___x_1897_, 1, v___x_1896_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_VCGen_unfoldTriple_spec__0___redArg(v___x_1897_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg___boxed(lean_object* v_goal_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v_res_1939_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(v_goal_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_);
v_res_1939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1939_, 0, _res.v0);
}
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec(v_a_1935_);
lean_dec_ref(v_a_1934_);
lean_dec(v_a_1933_);
lean_dec_ref(v_a_1932_);
lean_dec_ref(v_a_1931_);
return v_res_1939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elimTopPre(lean_object* v_goal_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
return l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(v_goal_1940_, v_a_1941_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___boxed(lean_object* v_goal_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_){
_start:
{
lean_object* v_res_1968_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elimTopPre(v_goal_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_);
v_res_1968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1968_, 0, _res.v0);
}
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
lean_dec(v_a_1964_);
lean_dec_ref(v_a_1963_);
lean_dec(v_a_1962_);
lean_dec_ref(v_a_1961_);
lean_dec(v_a_1960_);
lean_dec_ref(v_a_1959_);
lean_dec(v_a_1958_);
lean_dec(v_a_1957_);
lean_dec_ref(v_a_1956_);
return v_res_1968_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_RuleCache(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Std_WP(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_MaxFVar(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Init_Sym_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Entails(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_RuleCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_WP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_MaxFVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_VCGen_Entails(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_VCGen_RuleCache(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_VCGen_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Std_WP(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_MaxFVar(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Init_Sym_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_VCGen_Entails(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_VCGen_RuleCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_VCGen_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_WP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_MaxFVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Sym_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Entails(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_VCGen_Entails(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_VCGen_Entails(builtin);
}
#ifdef __cplusplus
}
#endif
