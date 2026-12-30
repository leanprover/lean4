// Lean compiler output
// Module: Lean.Meta.Sym.Simp.App
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Tactic.Simp.Types import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.InferType import Lean.Meta.Sym.Simp.CongrInfo import Lean.Meta.Sym.InstantiateMVarsS import Init.Omega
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResultCD(uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Simp_instInhabitedResult_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_removeUnnecessaryCasts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getCongrInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "congrFun'"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(219, 239, 156, 219, 118, 185, 235, 192)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(56, 82, 209, 127, 228, 246, 91, 162)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongrArg___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongrArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrFun"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 110, 174, 29, 249, 91, 125, 152)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "failed to build congruence proof, function expected"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.Simp.App"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpOverApplied.visit"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpOverApplied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpOverApplied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.propagateOverApplied.visit"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_propagateOverApplied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_propagateOverApplied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "function type expected"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.getFnType"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpFixedPrefix.go"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__7;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpFixedPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpFixedPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpInterlaced.go"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpInterlaced___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpInterlaced___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpInterlaced(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpInterlaced___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_pushResult(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpUsingCongrThm.simpEqArgs"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__3(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpUsingCongrThm"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___boxed(lean_object**);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__0;
static const lean_array_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpAppArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpAppArgRange.visit"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.Sym.Simp.simpAppArgRange"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "assertion violation: start < stop\n  "};
static const lean_object* l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgRange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpAppArgRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(lean_object* v_f_1_, lean_object* v_a_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___y_11_; lean_object* v___x_15_; uint8_t v_debug_16_; 
v___x_15_ = lean_st_ref_get(v___y_4_);
v_debug_16_ = lean_ctor_get_uint8(v___x_15_, sizeof(void*)*13);
lean_dec(v___x_15_);
if (v_debug_16_ == 0)
{
v___y_11_ = v___y_4_;
goto v___jp_10_;
}
else
{
lean_object* v___y_17_; uint8_t v___y_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_1_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___y_19_; uint8_t v___y_20_; 
lean_dec(v___y_17_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
lean_dec(v___y_19_);
v___y_11_ = v___y_4_;
goto v___jp_10_;
}
else
{
uint8_t v_tag_21_; 
lean_dec_ref(v_a_2_);
lean_dec_ref(v_f_1_);
v_tag_21_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_21_};
return _res;
}
}
else
{
uint8_t v_tag_22_; 
lean_dec_ref(v_a_2_);
lean_dec_ref(v_f_1_);
v_tag_22_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_22_};
return _res;
}
}
v___jp_10_:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Expr_app___override(v_f_1_, v_a_2_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_12_, v___y_11_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0___boxed(lean_object* v_f_23_, lean_object* v_a_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(v_f_23_, v_a_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0(lean_object* v_a_33_, lean_object* v_e_34_, lean_object* v_declName_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v___y_43_; uint8_t v___y_44_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_a_33_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_43_ = _res.v0;
v___y_44_ = _res.v1;
}
if (v___y_44_ == 0)
{
lean_object* v___y_45_; uint8_t v___y_46_; 
lean_inc(v___y_43_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_43_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
if (v___y_46_ == 0)
{
lean_object* v___y_47_; uint8_t v___y_48_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_34_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
lean_object* v___y_49_; uint8_t v___y_50_; 
lean_inc(v___y_47_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_47_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_49_ = _res.v0;
v___y_50_ = _res.v1;
}
if (v___y_50_ == 0)
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v_tag_56_; 
v___x_51_ = lean_box(0);
v___x_52_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_52_, 0, v___y_49_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
v___x_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_53_, 0, v___y_45_);
lean_ctor_set(v___x_53_, 1, v___x_52_);
v___x_54_ = l_Lean_mkConst(v_declName_35_, v___x_53_);
v___x_55_ = l_Lean_mkAppB(v___x_54_, v___y_43_, v___y_47_);
v_tag_56_ = 0;
struct lean_results_1 _res = {v___x_55_, v_tag_56_};
return _res;
}
else
{
uint8_t v_tag_57_; 
lean_dec(v___y_47_);
lean_dec(v___y_45_);
lean_dec(v___y_43_);
lean_dec(v_declName_35_);
v_tag_57_ = 1;
struct lean_results_1 _res = {v___y_49_, v_tag_57_};
return _res;
}
}
else
{
lean_dec(v___y_45_);
lean_dec(v___y_43_);
lean_dec(v_declName_35_);
struct lean_results_1 _res = {v___y_47_, v___y_48_};
return _res;
}
}
else
{
uint8_t v_tag_58_; 
lean_dec(v___y_43_);
lean_dec(v_declName_35_);
lean_dec_ref(v_e_34_);
v_tag_58_ = 1;
struct lean_results_1 _res = {v___y_45_, v_tag_58_};
return _res;
}
}
else
{
lean_dec(v_declName_35_);
lean_dec_ref(v_e_34_);
struct lean_results_1 _res = {v___y_43_, v___y_44_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0___boxed(lean_object* v_a_59_, lean_object* v_e_60_, lean_object* v_declName_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0(v_a_59_, v_e_60_, v_declName_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr___redArg(lean_object* v_e_79_, lean_object* v_f_80_, lean_object* v_a_81_, lean_object* v_fr_82_, lean_object* v_ar_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
uint8_t v___y_92_; 
if (lean_ptr_tag(v_fr_82_) == 0)
{
if (lean_ptr_tag(v_ar_83_) == 0)
{
uint8_t v_contextDependent_95_; 
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
lean_dec_ref(v_e_79_);
v_contextDependent_95_ = lean_ctor_get_uint8(v_fr_82_, 1);
lean_dec_ref_known(v_fr_82_, 0);
if (v_contextDependent_95_ == 0)
{
uint8_t v_contextDependent_96_; 
v_contextDependent_96_ = lean_ctor_get_uint8(v_ar_83_, 1);
lean_dec_ref_known(v_ar_83_, 0);
v___y_92_ = v_contextDependent_96_;
goto v___jp_91_;
}
else
{
lean_dec_ref_known(v_ar_83_, 0);
v___y_92_ = v_contextDependent_95_;
goto v___jp_91_;
}
}
else
{
uint8_t v_contextDependent_97_; lean_object* v_e_x27_98_; lean_object* v_proof_99_; uint8_t v_contextDependent_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_119_; 
v_contextDependent_97_ = lean_ctor_get_uint8(v_fr_82_, 1);
lean_dec_ref_known(v_fr_82_, 0);
v_e_x27_98_ = lean_ctor_get(v_ar_83_, 0);
v_proof_99_ = lean_ctor_get(v_ar_83_, 1);
v_contextDependent_100_ = lean_ctor_get_uint8(v_ar_83_, sizeof(void*)*2 + 1);
v_isSharedCheck_119_ = !lean_is_exclusive(v_ar_83_);
if (v_isSharedCheck_119_ == 0)
{
v___x_102_ = v_ar_83_;
v_isShared_103_ = v_isSharedCheck_119_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_proof_99_);
lean_inc(v_e_x27_98_);
lean_dec(v_ar_83_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_119_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___y_104_; uint8_t v___y_105_; 
lean_inc_ref(v_e_x27_98_);
lean_inc_ref(v_f_80_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(v_f_80_, v_e_x27_98_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
if (v___y_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___y_107_; uint8_t v___y_108_; 
v___x_106_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__1));
lean_inc_ref(v_a_81_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0(v_a_81_, v_e_79_, v___x_106_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
lean_object* v___x_109_; uint8_t v___x_110_; uint8_t v___y_112_; 
v___x_109_ = l_Lean_mkApp4(v___y_107_, v_a_81_, v_e_x27_98_, v_f_80_, v_proof_99_);
v___x_110_ = 0;
if (v_contextDependent_97_ == 0)
{
v___y_112_ = v_contextDependent_100_;
goto v___jp_111_;
}
else
{
v___y_112_ = v_contextDependent_97_;
goto v___jp_111_;
}
v___jp_111_:
{
lean_object* v___x_114_; 
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_109_);
lean_ctor_set(v___x_102_, 0, v___y_104_);
v___x_114_ = v___x_102_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v___y_104_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v___x_109_);
v___x_114_ = v_reuseFailAlloc_116_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
uint8_t v_tag_115_; 
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*2, v___x_110_);
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*2 + 1, v___y_112_);
v_tag_115_ = 0;
struct lean_results_1 _res = {v___x_114_, v_tag_115_};
return _res;
}
}
}
else
{
uint8_t v_tag_117_; 
lean_dec(v___y_104_);
lean_del_object(v___x_102_);
lean_dec_ref(v_proof_99_);
lean_dec_ref(v_e_x27_98_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
v_tag_117_ = 1;
struct lean_results_1 _res = {v___y_107_, v_tag_117_};
return _res;
}
}
else
{
uint8_t v_tag_118_; 
lean_del_object(v___x_102_);
lean_dec_ref(v_proof_99_);
lean_dec_ref(v_e_x27_98_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
lean_dec_ref(v_e_79_);
v_tag_118_ = 1;
struct lean_results_1 _res = {v___y_104_, v_tag_118_};
return _res;
}
}
}
}
else
{
if (lean_ptr_tag(v_ar_83_) == 0)
{
lean_object* v_e_x27_120_; lean_object* v_proof_121_; uint8_t v_contextDependent_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_142_; 
v_e_x27_120_ = lean_ctor_get(v_fr_82_, 0);
v_proof_121_ = lean_ctor_get(v_fr_82_, 1);
v_contextDependent_122_ = lean_ctor_get_uint8(v_fr_82_, sizeof(void*)*2 + 1);
v_isSharedCheck_142_ = !lean_is_exclusive(v_fr_82_);
if (v_isSharedCheck_142_ == 0)
{
v___x_124_ = v_fr_82_;
v_isShared_125_ = v_isSharedCheck_142_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_proof_121_);
lean_inc(v_e_x27_120_);
lean_dec(v_fr_82_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_142_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
uint8_t v_contextDependent_126_; lean_object* v___y_127_; uint8_t v___y_128_; 
v_contextDependent_126_ = lean_ctor_get_uint8(v_ar_83_, 1);
lean_dec_ref_known(v_ar_83_, 0);
lean_inc_ref(v_a_81_);
lean_inc_ref(v_e_x27_120_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(v_e_x27_120_, v_a_81_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
if (v___y_128_ == 0)
{
lean_object* v___x_129_; lean_object* v___y_130_; uint8_t v___y_131_; 
v___x_129_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__3));
lean_inc_ref(v_a_81_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0(v_a_81_, v_e_79_, v___x_129_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_130_ = _res.v0;
v___y_131_ = _res.v1;
}
if (v___y_131_ == 0)
{
lean_object* v___x_132_; uint8_t v___x_133_; uint8_t v___y_135_; 
v___x_132_ = l_Lean_mkApp4(v___y_130_, v_f_80_, v_e_x27_120_, v_proof_121_, v_a_81_);
v___x_133_ = 0;
if (v_contextDependent_122_ == 0)
{
v___y_135_ = v_contextDependent_126_;
goto v___jp_134_;
}
else
{
v___y_135_ = v_contextDependent_122_;
goto v___jp_134_;
}
v___jp_134_:
{
lean_object* v___x_137_; 
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 1, v___x_132_);
lean_ctor_set(v___x_124_, 0, v___y_127_);
v___x_137_ = v___x_124_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v___y_127_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_132_);
v___x_137_ = v_reuseFailAlloc_139_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
uint8_t v_tag_138_; 
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*2, v___x_133_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*2 + 1, v___y_135_);
v_tag_138_ = 0;
struct lean_results_1 _res = {v___x_137_, v_tag_138_};
return _res;
}
}
}
else
{
uint8_t v_tag_140_; 
lean_dec(v___y_127_);
lean_del_object(v___x_124_);
lean_dec_ref(v_proof_121_);
lean_dec_ref(v_e_x27_120_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
v_tag_140_ = 1;
struct lean_results_1 _res = {v___y_130_, v_tag_140_};
return _res;
}
}
else
{
uint8_t v_tag_141_; 
lean_del_object(v___x_124_);
lean_dec_ref(v_proof_121_);
lean_dec_ref(v_e_x27_120_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
lean_dec_ref(v_e_79_);
v_tag_141_ = 1;
struct lean_results_1 _res = {v___y_127_, v_tag_141_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_143_; lean_object* v_proof_144_; uint8_t v_contextDependent_145_; lean_object* v_e_x27_146_; lean_object* v_proof_147_; uint8_t v_contextDependent_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_167_; 
v_e_x27_143_ = lean_ctor_get(v_fr_82_, 0);
lean_inc_ref(v_e_x27_143_);
v_proof_144_ = lean_ctor_get(v_fr_82_, 1);
lean_inc_ref(v_proof_144_);
v_contextDependent_145_ = lean_ctor_get_uint8(v_fr_82_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fr_82_, 2);
v_e_x27_146_ = lean_ctor_get(v_ar_83_, 0);
v_proof_147_ = lean_ctor_get(v_ar_83_, 1);
v_contextDependent_148_ = lean_ctor_get_uint8(v_ar_83_, sizeof(void*)*2 + 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v_ar_83_);
if (v_isSharedCheck_167_ == 0)
{
v___x_150_ = v_ar_83_;
v_isShared_151_ = v_isSharedCheck_167_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_proof_147_);
lean_inc(v_e_x27_146_);
lean_dec(v_ar_83_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_167_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___y_152_; uint8_t v___y_153_; 
lean_inc_ref(v_e_x27_146_);
lean_inc_ref(v_e_x27_143_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(v_e_x27_143_, v_e_x27_146_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
if (v___y_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___y_155_; uint8_t v___y_156_; 
v___x_154_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__5));
lean_inc_ref(v_a_81_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongr___redArg___lam__0(v_a_81_, v_e_79_, v___x_154_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
if (v___y_156_ == 0)
{
lean_object* v___x_157_; uint8_t v___x_158_; uint8_t v___y_160_; 
v___x_157_ = l_Lean_mkApp6(v___y_155_, v_f_80_, v_e_x27_143_, v_a_81_, v_e_x27_146_, v_proof_144_, v_proof_147_);
v___x_158_ = 0;
if (v_contextDependent_145_ == 0)
{
v___y_160_ = v_contextDependent_148_;
goto v___jp_159_;
}
else
{
v___y_160_ = v_contextDependent_145_;
goto v___jp_159_;
}
v___jp_159_:
{
lean_object* v___x_162_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v___x_157_);
lean_ctor_set(v___x_150_, 0, v___y_152_);
v___x_162_ = v___x_150_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___y_152_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v___x_157_);
v___x_162_ = v_reuseFailAlloc_164_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
uint8_t v_tag_163_; 
lean_ctor_set_uint8(v___x_162_, sizeof(void*)*2, v___x_158_);
lean_ctor_set_uint8(v___x_162_, sizeof(void*)*2 + 1, v___y_160_);
v_tag_163_ = 0;
struct lean_results_1 _res = {v___x_162_, v_tag_163_};
return _res;
}
}
}
else
{
uint8_t v_tag_165_; 
lean_dec(v___y_152_);
lean_del_object(v___x_150_);
lean_dec_ref(v_proof_147_);
lean_dec_ref(v_e_x27_146_);
lean_dec_ref(v_proof_144_);
lean_dec_ref(v_e_x27_143_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
v_tag_165_ = 1;
struct lean_results_1 _res = {v___y_155_, v_tag_165_};
return _res;
}
}
else
{
uint8_t v_tag_166_; 
lean_del_object(v___x_150_);
lean_dec_ref(v_proof_147_);
lean_dec_ref(v_e_x27_146_);
lean_dec_ref(v_proof_144_);
lean_dec_ref(v_e_x27_143_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_f_80_);
lean_dec_ref(v_e_79_);
v_tag_166_ = 1;
struct lean_results_1 _res = {v___y_152_, v_tag_166_};
return _res;
}
}
}
}
v___jp_91_:
{
lean_object* v___x_93_; uint8_t v_tag_94_; 
v___x_93_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_92_);
v_tag_94_ = 0;
struct lean_results_1 _res = {v___x_93_, v_tag_94_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongr___redArg___boxed(lean_object* v_e_168_, lean_object* v_f_169_, lean_object* v_a_170_, lean_object* v_fr_171_, lean_object* v_ar_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_168_, v_f_169_, v_a_170_, v_fr_171_, v_ar_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr(lean_object* v_e_181_, lean_object* v_f_182_, lean_object* v_a_183_, lean_object* v_fr_184_, lean_object* v_ar_185_, lean_object* v_x_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_){
_start:
{
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_181_, v_f_182_, v_a_183_, v_fr_184_, v_ar_185_, v_a_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongr___boxed(lean_object* v_e_196_, lean_object* v_f_197_, lean_object* v_a_198_, lean_object* v_fr_199_, lean_object* v_ar_200_, lean_object* v_x_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
lean_object* v_res_209_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongr(v_e_196_, v_f_197_, v_a_198_, v_fr_199_, v_ar_200_, v_x_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v_a_207_);
lean_dec_ref(v_a_206_);
lean_dec(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(lean_object* v_e_210_, lean_object* v_f_211_, lean_object* v_a_212_, lean_object* v_ar_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_){
_start:
{
if (lean_ptr_tag(v_ar_213_) == 0)
{
uint8_t v_contextDependent_221_; lean_object* v___x_222_; uint8_t v_tag_223_; 
lean_dec_ref(v_a_212_);
lean_dec_ref(v_f_211_);
lean_dec_ref(v_e_210_);
v_contextDependent_221_ = lean_ctor_get_uint8(v_ar_213_, 1);
lean_dec_ref_known(v_ar_213_, 0);
v___x_222_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_221_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_222_, v_tag_223_};
return _res;
}
else
{
lean_object* v_e_x27_224_; lean_object* v_proof_225_; uint8_t v_contextDependent_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_256_; 
v_e_x27_224_ = lean_ctor_get(v_ar_213_, 0);
v_proof_225_ = lean_ctor_get(v_ar_213_, 1);
v_contextDependent_226_ = lean_ctor_get_uint8(v_ar_213_, sizeof(void*)*2 + 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v_ar_213_);
if (v_isSharedCheck_256_ == 0)
{
v___x_228_ = v_ar_213_;
v_isShared_229_ = v_isSharedCheck_256_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_proof_225_);
lean_inc(v_e_x27_224_);
lean_dec(v_ar_213_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_256_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___y_230_; uint8_t v___y_231_; 
lean_inc_ref(v_a_212_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_a_212_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v___y_230_ = _res.v0;
v___y_231_ = _res.v1;
}
if (v___y_231_ == 0)
{
lean_object* v___y_232_; uint8_t v___y_233_; 
lean_inc(v___y_230_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_230_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
if (v___y_233_ == 0)
{
lean_object* v___y_234_; uint8_t v___y_235_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_210_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
lean_object* v___y_236_; uint8_t v___y_237_; 
lean_inc(v___y_234_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_234_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
if (v___y_237_ == 0)
{
lean_object* v___y_238_; uint8_t v___y_239_; 
lean_inc_ref(v_e_x27_224_);
lean_inc_ref(v_f_211_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(v_f_211_, v_e_x27_224_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; lean_object* v___x_248_; 
v___x_240_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__1));
v___x_241_ = lean_box(0);
v___x_242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_242_, 0, v___y_236_);
lean_ctor_set(v___x_242_, 1, v___x_241_);
v___x_243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_243_, 0, v___y_232_);
lean_ctor_set(v___x_243_, 1, v___x_242_);
v___x_244_ = l_Lean_mkConst(v___x_240_, v___x_243_);
v___x_245_ = l_Lean_mkApp6(v___x_244_, v___y_230_, v___y_234_, v_a_212_, v_e_x27_224_, v_f_211_, v_proof_225_);
v___x_246_ = 0;
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 1, v___x_245_);
lean_ctor_set(v___x_228_, 0, v___y_238_);
v___x_248_ = v___x_228_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___y_238_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v___x_245_);
lean_ctor_set_uint8(v_reuseFailAlloc_250_, sizeof(void*)*2 + 1, v_contextDependent_226_);
v___x_248_ = v_reuseFailAlloc_250_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
uint8_t v_tag_249_; 
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*2, v___x_246_);
v_tag_249_ = 0;
struct lean_results_1 _res = {v___x_248_, v_tag_249_};
return _res;
}
}
else
{
uint8_t v_tag_251_; 
lean_dec(v___y_236_);
lean_dec(v___y_234_);
lean_dec(v___y_232_);
lean_dec(v___y_230_);
lean_del_object(v___x_228_);
lean_dec_ref(v_proof_225_);
lean_dec_ref(v_e_x27_224_);
lean_dec_ref(v_a_212_);
lean_dec_ref(v_f_211_);
v_tag_251_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_251_};
return _res;
}
}
else
{
uint8_t v_tag_252_; 
lean_dec(v___y_234_);
lean_dec(v___y_232_);
lean_dec(v___y_230_);
lean_del_object(v___x_228_);
lean_dec_ref(v_proof_225_);
lean_dec_ref(v_e_x27_224_);
lean_dec_ref(v_a_212_);
lean_dec_ref(v_f_211_);
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_236_, v_tag_252_};
return _res;
}
}
else
{
uint8_t v_tag_253_; 
lean_dec(v___y_232_);
lean_dec(v___y_230_);
lean_del_object(v___x_228_);
lean_dec_ref(v_proof_225_);
lean_dec_ref(v_e_x27_224_);
lean_dec_ref(v_a_212_);
lean_dec_ref(v_f_211_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_234_, v_tag_253_};
return _res;
}
}
else
{
uint8_t v_tag_254_; 
lean_dec(v___y_230_);
lean_del_object(v___x_228_);
lean_dec_ref(v_proof_225_);
lean_dec_ref(v_e_x27_224_);
lean_dec_ref(v_a_212_);
lean_dec_ref(v_f_211_);
lean_dec_ref(v_e_210_);
v_tag_254_ = 1;
struct lean_results_1 _res = {v___y_232_, v_tag_254_};
return _res;
}
}
else
{
uint8_t v_tag_255_; 
lean_del_object(v___x_228_);
lean_dec_ref(v_proof_225_);
lean_dec_ref(v_e_x27_224_);
lean_dec_ref(v_a_212_);
lean_dec_ref(v_f_211_);
lean_dec_ref(v_e_210_);
v_tag_255_ = 1;
struct lean_results_1 _res = {v___y_230_, v_tag_255_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongrArg___redArg___boxed(lean_object* v_e_257_, lean_object* v_f_258_, lean_object* v_a_259_, lean_object* v_ar_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_e_257_, v_f_258_, v_a_259_, v_ar_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongrArg(lean_object* v_e_269_, lean_object* v_f_270_, lean_object* v_a_271_, lean_object* v_ar_272_, lean_object* v_x_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
return l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_e_269_, v_f_270_, v_a_271_, v_ar_272_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkCongrArg___boxed(lean_object* v_e_283_, lean_object* v_f_284_, lean_object* v_a_285_, lean_object* v_ar_286_, lean_object* v_x_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongrArg(v_e_283_, v_f_284_, v_a_285_, v_ar_286_, v_x_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
return v_res_295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0_spec__0(lean_object* v_msgData_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___x_302_; lean_object* v_env_303_; uint8_t v___x_304_; lean_object* v_env_305_; lean_object* v___x_306_; lean_object* v_toCold_307_; lean_object* v_mctx_308_; lean_object* v_lctx_309_; lean_object* v_options_310_; lean_object* v___x_311_; lean_object* v___x_312_; uint8_t v_tag_313_; 
v___x_302_ = lean_st_ref_get(v___y_300_);
v_env_303_ = lean_ctor_get(v___x_302_, 0);
lean_inc_ref(v_env_303_);
lean_dec(v___x_302_);
v___x_304_ = 0;
v_env_305_ = l_Lean_Environment_setRecordingDeps(v_env_303_, v___x_304_);
v___x_306_ = lean_st_ref_get(v___y_298_);
v_toCold_307_ = lean_ctor_get(v___y_299_, 0);
v_mctx_308_ = lean_ctor_get(v___x_306_, 0);
lean_inc_ref(v_mctx_308_);
lean_dec(v___x_306_);
v_lctx_309_ = lean_ctor_get(v___y_297_, 2);
v_options_310_ = lean_ctor_get(v_toCold_307_, 2);
lean_inc_ref(v_options_310_);
lean_inc_ref(v_lctx_309_);
v___x_311_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_311_, 0, v_env_305_);
lean_ctor_set(v___x_311_, 1, v_mctx_308_);
lean_ctor_set(v___x_311_, 2, v_lctx_309_);
lean_ctor_set(v___x_311_, 3, v_options_310_);
v___x_312_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v_msgData_296_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_312_, v_tag_313_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0_spec__0___boxed(lean_object* v_msgData_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_){
_start:
{
lean_object* v_res_320_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0_spec__0(v_msgData_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_);
v_res_320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_320_, 0, _res.v0);
}
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
lean_dec(v___y_316_);
lean_dec_ref(v___y_315_);
return v_res_320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg(lean_object* v_msg_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_ref_327_; lean_object* v___y_328_; uint8_t v___y_329_; lean_object* v___x_330_; uint8_t v_tag_331_; 
v_ref_327_ = lean_ctor_get(v___y_324_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0_spec__0(v_msg_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
lean_inc(v_ref_327_);
v___x_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_330_, 0, v_ref_327_);
lean_ctor_set(v___x_330_, 1, v___y_328_);
v_tag_331_ = 1;
struct lean_results_1 _res = {v___x_330_, v_tag_331_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg___boxed(lean_object* v_msg_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v_res_338_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg(v_msg_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
return v_res_338_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__3(void){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__2));
v___x_344_ = l_Lean_stringToMessageData(v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(lean_object* v_e_345_, lean_object* v_f_346_, lean_object* v_a_347_, lean_object* v_f_x27_348_, lean_object* v_hf_349_, uint8_t v_done_350_, uint8_t v_contextDependent_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v___y_359_; uint8_t v___y_360_; 
lean_inc_ref(v_f_346_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_f_346_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
if (v___y_360_ == 0)
{
lean_object* v___y_361_; uint8_t v___y_362_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___y_359_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
if (lean_obj_tag(v___y_361_) == 7)
{
lean_object* v_binderName_363_; lean_object* v_body_364_; lean_object* v___y_365_; uint8_t v___y_366_; 
v_binderName_363_ = lean_ctor_get(v___y_361_, 0);
lean_inc(v_binderName_363_);
v_body_364_ = lean_ctor_get(v___y_361_, 2);
lean_inc_ref(v_body_364_);
lean_dec_ref_known(v___y_361_, 3);
lean_inc_ref(v_a_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_a_347_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
lean_object* v___y_367_; uint8_t v___y_368_; 
lean_inc(v___y_365_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_365_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
if (v___y_368_ == 0)
{
lean_object* v___y_369_; uint8_t v___y_370_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_345_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
lean_object* v___y_371_; uint8_t v___y_372_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_369_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
if (v___y_372_ == 0)
{
uint8_t v___x_373_; lean_object* v___x_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
v___x_373_ = 0;
lean_inc(v___y_365_);
v___x_374_ = l_Lean_mkLambda(v_binderName_363_, v___x_373_, v___y_365_, v_body_364_);
lean_inc_ref(v_a_347_);
lean_inc_ref(v_f_x27_348_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Simp_mkCongr_spec__0(v_f_x27_348_, v_a_347_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v_tag_384_; 
v___x_377_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__1));
v___x_378_ = lean_box(0);
v___x_379_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_379_, 0, v___y_371_);
lean_ctor_set(v___x_379_, 1, v___x_378_);
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___y_367_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
v___x_381_ = l_Lean_mkConst(v___x_377_, v___x_380_);
v___x_382_ = l_Lean_mkApp6(v___x_381_, v___y_365_, v___x_374_, v_f_346_, v_f_x27_348_, v_hf_349_, v_a_347_);
v___x_383_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_383_, 0, v___y_375_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
lean_ctor_set_uint8(v___x_383_, sizeof(void*)*2, v_done_350_);
lean_ctor_set_uint8(v___x_383_, sizeof(void*)*2 + 1, v_contextDependent_351_);
v_tag_384_ = 0;
struct lean_results_1 _res = {v___x_383_, v_tag_384_};
return _res;
}
else
{
uint8_t v_tag_385_; 
lean_dec_ref(v___x_374_);
lean_dec(v___y_371_);
lean_dec(v___y_367_);
lean_dec(v___y_365_);
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_385_};
return _res;
}
}
else
{
uint8_t v_tag_386_; 
lean_dec(v___y_367_);
lean_dec(v___y_365_);
lean_dec_ref(v_body_364_);
lean_dec(v_binderName_363_);
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_371_, v_tag_386_};
return _res;
}
}
else
{
uint8_t v_tag_387_; 
lean_dec(v___y_367_);
lean_dec(v___y_365_);
lean_dec_ref(v_body_364_);
lean_dec(v_binderName_363_);
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_369_, v_tag_387_};
return _res;
}
}
else
{
uint8_t v_tag_388_; 
lean_dec(v___y_365_);
lean_dec_ref(v_body_364_);
lean_dec(v_binderName_363_);
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
lean_dec_ref(v_e_345_);
v_tag_388_ = 1;
struct lean_results_1 _res = {v___y_367_, v_tag_388_};
return _res;
}
}
else
{
uint8_t v_tag_389_; 
lean_dec_ref(v_body_364_);
lean_dec(v_binderName_363_);
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
lean_dec_ref(v_e_345_);
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_365_, v_tag_389_};
return _res;
}
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
lean_dec(v___y_361_);
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_e_345_);
v___x_390_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__3, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___closed__3);
v___x_391_ = l_Lean_indentExpr(v_f_346_);
v___x_392_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_390_);
lean_ctor_set(v___x_392_, 1, v___x_391_);
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg(v___x_392_, v_a_354_, v_a_355_, v_a_356_, v_a_357_);
}
}
else
{
uint8_t v_tag_395_; 
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
lean_dec_ref(v_e_345_);
v_tag_395_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_395_};
return _res;
}
}
else
{
uint8_t v_tag_396_; 
lean_dec_ref(v_hf_349_);
lean_dec_ref(v_f_x27_348_);
lean_dec_ref(v_a_347_);
lean_dec_ref(v_f_346_);
lean_dec_ref(v_e_345_);
v_tag_396_ = 1;
struct lean_results_1 _res = {v___y_359_, v_tag_396_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg___boxed(lean_object* v_e_397_, lean_object* v_f_398_, lean_object* v_a_399_, lean_object* v_f_x27_400_, lean_object* v_hf_401_, lean_object* v_done_402_, lean_object* v_contextDependent_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
uint8_t v_done_boxed_411_; uint8_t v_contextDependent_boxed_412_; lean_object* v_res_413_; 
v_done_boxed_411_ = lean_unbox(v_done_402_);
v_contextDependent_boxed_412_ = lean_unbox(v_contextDependent_403_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_397_, v_f_398_, v_a_399_, v_f_x27_400_, v_hf_401_, v_done_boxed_411_, v_contextDependent_boxed_412_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun(lean_object* v_e_414_, lean_object* v_f_415_, lean_object* v_a_416_, lean_object* v_f_x27_417_, lean_object* v_hf_418_, lean_object* v_x_419_, uint8_t v_done_420_, uint8_t v_contextDependent_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_414_, v_f_415_, v_a_416_, v_f_x27_417_, v_hf_418_, v_done_420_, v_contextDependent_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___boxed(lean_object* v_e_431_, lean_object* v_f_432_, lean_object* v_a_433_, lean_object* v_f_x27_434_, lean_object* v_hf_435_, lean_object* v_x_436_, lean_object* v_done_437_, lean_object* v_contextDependent_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
uint8_t v_done_boxed_446_; uint8_t v_contextDependent_boxed_447_; lean_object* v_res_448_; 
v_done_boxed_446_ = lean_unbox(v_done_437_);
v_contextDependent_boxed_447_ = lean_unbox(v_contextDependent_438_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun(v_e_431_, v_f_432_, v_a_433_, v_f_x27_434_, v_hf_435_, v_x_436_, v_done_boxed_446_, v_contextDependent_boxed_447_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_);
v_res_448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_448_, 0, _res.v0);
}
lean_dec(v_a_444_);
lean_dec_ref(v_a_443_);
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
return v_res_448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0(lean_object* v_00_u03b1_449_, lean_object* v_msg_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg(v_msg_450_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___boxed(lean_object* v_00_u03b1_460_, lean_object* v_msg_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v_res_469_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0(v_00_u03b1_460_, v_msg_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
v_res_469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_469_, 0, _res.v0);
}
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
return v_res_469_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0(void){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
return v___x_470_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(lean_object* v_msg_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v___x_482_; lean_object* v___x_6396__overap_483_; lean_object* v___x_484_; 
v___x_482_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0);
v___x_6396__overap_483_ = lean_panic_fn_borrowed(v___x_482_, v_msg_471_);
lean_inc(v___y_480_);
lean_inc_ref(v___y_479_);
lean_inc(v___y_478_);
lean_inc_ref(v___y_477_);
lean_inc(v___y_476_);
lean_inc_ref(v___y_475_);
lean_inc(v___y_474_);
lean_inc_ref(v___y_473_);
lean_inc(v___y_472_);
v___x_484_ = lean_apply_10(v___x_6396__overap_483_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_484_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_484_);
lean_dec_ref(v___x_484_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___boxed(lean_object* v_msg_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v_res_496_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v_msg_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v_res_496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_496_, 0, _res.v0);
}
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec(v___y_492_);
lean_dec_ref(v___y_491_);
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
return v_res_496_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__3(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_500_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_501_ = lean_unsigned_to_nat(55u);
v___x_502_ = lean_unsigned_to_nat(140u);
v___x_503_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__1));
v___x_504_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_505_ = l_mkPanicMessageWithDecl(v___x_504_, v___x_503_, v___x_502_, v___x_501_, v___x_500_);
return v___x_505_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__4(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_506_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_507_ = lean_unsigned_to_nat(13u);
v___x_508_ = lean_unsigned_to_nat(152u);
v___x_509_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__1));
v___x_510_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_511_ = l_mkPanicMessageWithDecl(v___x_510_, v___x_509_, v___x_508_, v___x_507_, v___x_506_);
return v___x_511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(lean_object* v_simpFn_512_, lean_object* v_e_513_, lean_object* v_i_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_525_ = lean_unsigned_to_nat(0u);
v___x_526_ = lean_nat_dec_eq(v_i_514_, v___x_525_);
if (v___x_526_ == 0)
{
switch(lean_ptr_tag(v_e_513_))
{
case 10:
{
lean_object* v_expr_527_; 
v_expr_527_ = lean_ctor_get(v_e_513_, 1);
lean_inc_ref(v_expr_527_);
lean_dec_ref_known(v_e_513_, 2);
v_e_513_ = v_expr_527_;
goto _start;
}
case 5:
{
lean_object* v_fn_530_; lean_object* v_arg_531_; lean_object* v___x_532_; lean_object* v_i_533_; lean_object* v___y_534_; uint8_t v___y_535_; 
v_fn_530_ = lean_ctor_get(v_e_513_, 0);
lean_inc_ref_n(v_fn_530_, 2);
v_arg_531_ = lean_ctor_get(v_e_513_, 1);
lean_inc_ref(v_arg_531_);
v___x_532_ = lean_unsigned_to_nat(1u);
v_i_533_ = lean_nat_sub(v_i_514_, v___x_532_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v_simpFn_512_, v_fn_530_, v_i_533_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
v___y_534_ = _res.v0;
v___y_535_ = _res.v1;
}
lean_dec(v_i_533_);
if (v___y_535_ == 0)
{
lean_object* v___y_536_; uint8_t v___y_537_; 
lean_inc_ref(v_fn_530_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_fn_530_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
if (v___y_537_ == 0)
{
lean_object* v___y_538_; uint8_t v___y_539_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___y_536_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
v___y_538_ = _res.v0;
v___y_539_ = _res.v1;
}
if (v___y_539_ == 0)
{
if (lean_obj_tag(v___y_538_) == 7)
{
lean_object* v_binderType_540_; lean_object* v_body_541_; uint8_t v___x_542_; 
v_binderType_540_ = lean_ctor_get(v___y_538_, 1);
lean_inc_ref(v_binderType_540_);
v_body_541_ = lean_ctor_get(v___y_538_, 2);
lean_inc_ref(v_body_541_);
lean_dec_ref_known(v___y_538_, 3);
v___x_542_ = l_Lean_Expr_hasLooseBVars(v_body_541_);
lean_dec_ref(v_body_541_);
if (v___x_542_ == 0)
{
lean_object* v___y_543_; uint8_t v___y_544_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_540_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
uint8_t v___x_545_; 
v___x_545_ = lean_unbox(v___y_543_);
lean_dec(v___y_543_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; 
lean_inc_ref(v_arg_531_);
v___x_546_ = lean_sym_simp(v_arg_531_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
if (lean_ptr_tag(v___x_546_) == 0)
{
lean_object* v_a_547_; 
v_a_547_ = lean_ctor_get(v___x_546_, 0);
lean_inc(v_a_547_);
lean_dec_ref_known(v___x_546_, 1);
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_513_, v_fn_530_, v_arg_531_, v___y_534_, v_a_547_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
}
else
{
lean_dec(v___y_534_);
lean_dec_ref(v_arg_531_);
lean_dec_ref(v_fn_530_);
lean_dec_ref_known(v_e_513_, 2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_546_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_546_);
lean_dec_ref(v___x_546_);
return _res;
}
}
else
{
lean_object* v___x_550_; 
v___x_550_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_550_, 0, v___x_526_);
lean_ctor_set_uint8(v___x_550_, 1, v___x_526_);
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_513_, v_fn_530_, v_arg_531_, v___y_534_, v___x_550_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
}
}
else
{
uint8_t v_tag_553_; 
lean_dec(v___y_534_);
lean_dec_ref(v_arg_531_);
lean_dec_ref_known(v_e_513_, 2);
lean_dec_ref(v_fn_530_);
v_tag_553_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_553_};
return _res;
}
}
else
{
lean_dec_ref(v_binderType_540_);
if (lean_obj_tag(v___y_534_) == 0)
{
uint8_t v_contextDependent_554_; lean_object* v___x_555_; uint8_t v_tag_556_; 
lean_dec_ref(v_arg_531_);
lean_dec_ref(v_fn_530_);
lean_dec_ref_known(v_e_513_, 2);
v_contextDependent_554_ = lean_ctor_get_uint8(v___y_534_, 1);
lean_dec_ref_known(v___y_534_, 0);
v___x_555_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_554_);
v_tag_556_ = 0;
struct lean_results_1 _res = {v___x_555_, v_tag_556_};
return _res;
}
else
{
lean_object* v_e_x27_557_; lean_object* v_proof_558_; uint8_t v_contextDependent_559_; 
v_e_x27_557_ = lean_ctor_get(v___y_534_, 0);
lean_inc_ref(v_e_x27_557_);
v_proof_558_ = lean_ctor_get(v___y_534_, 1);
lean_inc_ref(v_proof_558_);
v_contextDependent_559_ = lean_ctor_get_uint8(v___y_534_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_534_, 2);
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_513_, v_fn_530_, v_arg_531_, v_e_x27_557_, v_proof_558_, v___x_526_, v_contextDependent_559_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
}
}
}
else
{
lean_object* v___x_562_; 
lean_dec(v___y_538_);
lean_dec(v___y_534_);
lean_dec_ref(v_arg_531_);
lean_dec_ref(v_fn_530_);
lean_dec_ref_known(v_e_513_, 2);
v___x_562_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__3, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__3);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_562_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
}
}
else
{
uint8_t v_tag_565_; 
lean_dec(v___y_534_);
lean_dec_ref(v_arg_531_);
lean_dec_ref_known(v_e_513_, 2);
lean_dec_ref(v_fn_530_);
v_tag_565_ = 1;
struct lean_results_1 _res = {v___y_538_, v_tag_565_};
return _res;
}
}
else
{
uint8_t v_tag_566_; 
lean_dec(v___y_534_);
lean_dec_ref(v_arg_531_);
lean_dec_ref_known(v_e_513_, 2);
lean_dec_ref(v_fn_530_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v___y_536_, v_tag_566_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_531_);
lean_dec_ref(v_fn_530_);
lean_dec_ref_known(v_e_513_, 2);
struct lean_results_1 _res = {v___y_534_, v___y_535_};
return _res;
}
}
default: 
{
lean_object* v___x_567_; 
lean_dec_ref(v_e_513_);
lean_dec_ref(v_simpFn_512_);
v___x_567_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__4, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__4);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_567_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_);
}
}
}
else
{
lean_object* v___x_570_; 
lean_inc(v_a_523_);
lean_inc_ref(v_a_522_);
lean_inc(v_a_521_);
lean_inc_ref(v_a_520_);
lean_inc(v_a_519_);
lean_inc_ref(v_a_518_);
lean_inc(v_a_517_);
lean_inc_ref(v_a_516_);
lean_inc(v_a_515_);
v___x_570_ = lean_apply_11(v_simpFn_512_, v_e_513_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_570_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_570_);
lean_dec_ref(v___x_570_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___boxed(lean_object* v_simpFn_571_, lean_object* v_e_572_, lean_object* v_i_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v_res_584_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v_simpFn_571_, v_e_572_, v_i_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_);
v_res_584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_584_, 0, _res.v0);
}
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
lean_dec(v_a_578_);
lean_dec_ref(v_a_577_);
lean_dec(v_a_576_);
lean_dec_ref(v_a_575_);
lean_dec(v_a_574_);
lean_dec(v_i_573_);
return v_res_584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpOverApplied(lean_object* v_e_585_, lean_object* v_numArgs_586_, lean_object* v_simpFn_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v_simpFn_587_, v_e_585_, v_numArgs_586_, v_a_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpOverApplied___boxed(lean_object* v_e_600_, lean_object* v_numArgs_601_, lean_object* v_simpFn_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpOverApplied(v_e_600_, v_numArgs_601_, v_simpFn_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec(v_numArgs_601_);
return v_res_613_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__1(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_615_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_616_ = lean_unsigned_to_nat(13u);
v___x_617_ = lean_unsigned_to_nat(189u);
v___x_618_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__0));
v___x_619_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_620_ = l_mkPanicMessageWithDecl(v___x_619_, v___x_618_, v___x_617_, v___x_616_, v___x_615_);
return v___x_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit(lean_object* v_simpFn_621_, lean_object* v_e_622_, lean_object* v_i_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_634_ = lean_unsigned_to_nat(0u);
v___x_635_ = lean_nat_dec_eq(v_i_623_, v___x_634_);
if (v___x_635_ == 0)
{
if (lean_ptr_tag(v_e_622_) == 5)
{
lean_object* v_fn_636_; lean_object* v_arg_637_; lean_object* v___x_638_; lean_object* v_i_639_; lean_object* v___y_640_; uint8_t v___y_641_; 
v_fn_636_ = lean_ctor_get(v_e_622_, 0);
lean_inc_ref_n(v_fn_636_, 2);
v_arg_637_ = lean_ctor_get(v_e_622_, 1);
lean_inc_ref(v_arg_637_);
v___x_638_ = lean_unsigned_to_nat(1u);
v_i_639_ = lean_nat_sub(v_i_623_, v___x_638_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit(v_simpFn_621_, v_fn_636_, v_i_639_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
v___y_640_ = _res.v0;
v___y_641_ = _res.v1;
}
lean_dec(v_i_639_);
if (v___y_641_ == 0)
{
if (lean_obj_tag(v___y_640_) == 0)
{
lean_dec_ref(v_arg_637_);
lean_dec_ref_known(v_e_622_, 2);
lean_dec_ref(v_fn_636_);
struct lean_results_1 _res = {v___y_640_, v___y_641_};
return _res;
}
else
{
lean_object* v_e_x27_642_; lean_object* v_proof_643_; uint8_t v_done_644_; uint8_t v_contextDependent_645_; 
v_e_x27_642_ = lean_ctor_get(v___y_640_, 0);
lean_inc_ref(v_e_x27_642_);
v_proof_643_ = lean_ctor_get(v___y_640_, 1);
lean_inc_ref(v_proof_643_);
v_done_644_ = lean_ctor_get_uint8(v___y_640_, sizeof(void*)*2);
v_contextDependent_645_ = lean_ctor_get_uint8(v___y_640_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_640_, 2);
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_622_, v_fn_636_, v_arg_637_, v_e_x27_642_, v_proof_643_, v_done_644_, v_contextDependent_645_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
}
}
else
{
lean_dec_ref(v_arg_637_);
lean_dec_ref_known(v_e_622_, 2);
lean_dec_ref(v_fn_636_);
struct lean_results_1 _res = {v___y_640_, v___y_641_};
return _res;
}
}
else
{
lean_object* v___x_648_; 
lean_dec_ref(v_e_622_);
lean_dec_ref(v_simpFn_621_);
v___x_648_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__1, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_648_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
}
}
else
{
lean_object* v___x_651_; 
lean_inc(v_a_632_);
lean_inc_ref(v_a_631_);
lean_inc(v_a_630_);
lean_inc_ref(v_a_629_);
lean_inc(v_a_628_);
lean_inc_ref(v_a_627_);
lean_inc(v_a_626_);
lean_inc_ref(v_a_625_);
lean_inc(v_a_624_);
v___x_651_ = lean_apply_11(v_simpFn_621_, v_e_622_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_651_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_651_);
lean_dec_ref(v___x_651_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit___boxed(lean_object* v_simpFn_652_, lean_object* v_e_653_, lean_object* v_i_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
lean_object* v_res_665_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit(v_simpFn_652_, v_e_653_, v_i_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
lean_dec(v_a_655_);
lean_dec(v_i_654_);
return v_res_665_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_propagateOverApplied(lean_object* v_e_666_, lean_object* v_numArgs_667_, lean_object* v_simpFn_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_propagateOverApplied_visit(v_simpFn_668_, v_e_666_, v_numArgs_667_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_propagateOverApplied___boxed(lean_object* v_e_681_, lean_object* v_numArgs_682_, lean_object* v_simpFn_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_propagateOverApplied(v_e_681_, v_numArgs_682_, v_simpFn_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_a_690_);
lean_dec_ref(v_a_689_);
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec(v_a_684_);
lean_dec(v_numArgs_682_);
return v_res_694_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__1(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__0));
v___x_697_ = l_Lean_stringToMessageData(v___x_696_);
return v___x_697_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(lean_object* v_type_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
uint8_t v___x_706_; 
v___x_706_ = l_Lean_Expr_isForall(v_type_698_);
if (v___x_706_ == 0)
{
lean_object* v___y_707_; uint8_t v___y_708_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_698_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
uint8_t v___x_709_; 
v___x_709_ = l_Lean_Expr_isForall(v___y_707_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___y_714_; uint8_t v___y_715_; uint8_t v_tag_716_; 
v___x_710_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__1, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___closed__1);
v___x_711_ = l_Lean_MessageData_ofExpr(v___y_707_);
v___x_712_ = l_Lean_indentD(v___x_711_);
v___x_713_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_710_);
lean_ctor_set(v___x_713_, 1, v___x_712_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun_spec__0___redArg(v___x_713_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
v_tag_716_ = 1;
struct lean_results_1 _res = {v___y_714_, v_tag_716_};
return _res;
}
else
{
return l_Lean_Meta_Sym_shareCommonInc(v___y_707_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
}
}
else
{
struct lean_results_1 _res = {v___y_707_, v___y_708_};
return _res;
}
}
else
{
uint8_t v_tag_719_; 
v_tag_719_ = 0;
struct lean_results_1 _res = {v_type_698_, v_tag_719_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall___boxed(lean_object* v_type_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(v_type_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
return v_res_728_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___closed__0(void){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_729_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0(lean_object* v_msg_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v___x_738_; lean_object* v___x_728__overap_739_; lean_object* v___x_740_; 
v___x_738_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___closed__0);
v___x_728__overap_739_ = lean_panic_fn_borrowed(v___x_738_, v_msg_730_);
lean_inc(v___y_736_);
lean_inc_ref(v___y_735_);
lean_inc(v___y_734_);
lean_inc_ref(v___y_733_);
lean_inc(v___y_732_);
lean_inc_ref(v___y_731_);
v___x_740_ = lean_apply_7(v___x_728__overap_739_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_740_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_740_);
lean_dec_ref(v___x_740_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0___boxed(lean_object* v_msg_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0(v_msg_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
return v_res_749_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__1(void){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_751_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_752_ = lean_unsigned_to_nat(47u);
v___x_753_ = lean_unsigned_to_nat(220u);
v___x_754_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__0));
v___x_755_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_756_ = l_mkPanicMessageWithDecl(v___x_755_, v___x_754_, v___x_753_, v___x_752_, v___x_751_);
return v___x_756_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType(lean_object* v_e_757_, lean_object* v_n_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
lean_object* v_zero_766_; uint8_t v_isZero_767_; 
v_zero_766_ = lean_unsigned_to_nat(0u);
v_isZero_767_ = lean_nat_dec_eq(v_n_758_, v_zero_766_);
if (v_isZero_767_ == 1)
{
return l_Lean_Meta_Sym_inferType(v_e_757_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
}
else
{
lean_object* v_one_770_; lean_object* v_n_771_; lean_object* v___x_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
v_one_770_ = lean_unsigned_to_nat(1u);
v_n_771_ = lean_nat_sub(v_n_758_, v_one_770_);
v___x_772_ = l_Lean_Expr_appFn_x21(v_e_757_);
lean_dec_ref(v_e_757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType(v___x_772_, v_n_771_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
lean_dec(v_n_771_);
if (v___y_774_ == 0)
{
lean_object* v___y_775_; uint8_t v___y_776_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(v___y_773_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
if (v___y_776_ == 0)
{
if (lean_obj_tag(v___y_775_) == 7)
{
lean_object* v_body_777_; uint8_t v_tag_778_; 
v_body_777_ = lean_ctor_get(v___y_775_, 2);
lean_inc_ref(v_body_777_);
lean_dec_ref_known(v___y_775_, 3);
v_tag_778_ = 0;
struct lean_results_1 _res = {v_body_777_, v_tag_778_};
return _res;
}
else
{
lean_object* v___x_779_; 
lean_dec(v___y_775_);
v___x_779_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__1, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType_spec__0(v___x_779_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
}
}
else
{
struct lean_results_1 _res = {v___y_775_, v___y_776_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_773_, v___y_774_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType___boxed(lean_object* v_e_782_, lean_object* v_n_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_){
_start:
{
lean_object* v_res_791_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType(v_e_782_, v_n_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
v_res_791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_791_, 0, _res.v0);
}
lean_dec(v_a_789_);
lean_dec_ref(v_a_788_);
lean_dec(v_a_787_);
lean_dec_ref(v_a_786_);
lean_dec(v_a_785_);
lean_dec_ref(v_a_784_);
lean_dec(v_n_783_);
return v_res_791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(lean_object* v_f_792_, lean_object* v_a_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_){
_start:
{
lean_object* v___y_802_; lean_object* v___x_806_; uint8_t v_debug_807_; 
v___x_806_ = lean_st_ref_get(v___y_795_);
v_debug_807_ = lean_ctor_get_uint8(v___x_806_, sizeof(void*)*13);
lean_dec(v___x_806_);
if (v_debug_807_ == 0)
{
v___y_802_ = v___y_795_;
goto v___jp_801_;
}
else
{
lean_object* v___y_808_; uint8_t v___y_809_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_792_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
lean_object* v___y_810_; uint8_t v___y_811_; 
lean_dec(v___y_808_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
lean_dec(v___y_810_);
v___y_802_ = v___y_795_;
goto v___jp_801_;
}
else
{
uint8_t v_tag_812_; 
lean_dec_ref(v_a_793_);
lean_dec_ref(v_f_792_);
v_tag_812_ = 1;
struct lean_results_1 _res = {v___y_810_, v_tag_812_};
return _res;
}
}
else
{
uint8_t v_tag_813_; 
lean_dec_ref(v_a_793_);
lean_dec_ref(v_f_792_);
v_tag_813_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_813_};
return _res;
}
}
v___jp_801_:
{
lean_object* v___x_803_; 
v___x_803_ = l_Lean_Expr_app___override(v_f_792_, v_a_793_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_803_, v___y_802_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg___boxed(lean_object* v_f_814_, lean_object* v_a_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(v_f_814_, v_a_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
return v_res_823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0(lean_object* v_f_824_, lean_object* v_a_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(v_f_824_, v_a_825_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___boxed(lean_object* v_f_838_, lean_object* v_a_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0(v_f_838_, v_a_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(lean_object* v_msg_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
lean_object* v___x_862_; lean_object* v___x_26274__overap_863_; lean_object* v___x_864_; 
v___x_862_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0);
v___x_26274__overap_863_ = lean_panic_fn_borrowed(v___x_862_, v_msg_851_);
lean_inc(v___y_860_);
lean_inc_ref(v___y_859_);
lean_inc(v___y_858_);
lean_inc_ref(v___y_857_);
lean_inc(v___y_856_);
lean_inc_ref(v___y_855_);
lean_inc(v___y_854_);
lean_inc_ref(v___y_853_);
lean_inc(v___y_852_);
v___x_864_ = lean_apply_10(v___x_26274__overap_863_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_864_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_864_);
lean_dec_ref(v___x_864_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1___boxed(lean_object* v_msg_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(v_msg_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
return v_res_876_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_880_ = lean_box(0);
v___x_881_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__1));
v___x_882_ = l_Lean_Expr_const___override(v___x_881_, v___x_880_);
return v___x_882_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__4(void){
_start:
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_884_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_885_ = lean_unsigned_to_nat(52u);
v___x_886_ = lean_unsigned_to_nat(282u);
v___x_887_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3));
v___x_888_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_889_ = l_mkPanicMessageWithDecl(v___x_888_, v___x_887_, v___x_886_, v___x_885_, v___x_884_);
return v___x_889_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__5(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_890_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_891_ = lean_unsigned_to_nat(52u);
v___x_892_ = lean_unsigned_to_nat(274u);
v___x_893_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3));
v___x_894_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_895_ = l_mkPanicMessageWithDecl(v___x_894_, v___x_893_, v___x_892_, v___x_891_, v___x_890_);
return v___x_895_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__6(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_896_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_897_ = lean_unsigned_to_nat(52u);
v___x_898_ = lean_unsigned_to_nat(289u);
v___x_899_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3));
v___x_900_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_901_ = l_mkPanicMessageWithDecl(v___x_900_, v___x_899_, v___x_898_, v___x_897_, v___x_896_);
return v___x_901_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__7(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_902_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_903_ = lean_unsigned_to_nat(26u);
v___x_904_ = lean_unsigned_to_nat(267u);
v___x_905_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__3));
v___x_906_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_907_ = l_mkPanicMessageWithDecl(v___x_906_, v___x_905_, v___x_904_, v___x_903_, v___x_902_);
return v___x_907_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__9(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_910_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2);
v___x_911_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v___x_912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_912_, 0, v___x_911_);
lean_ctor_set(v___x_912_, 1, v___x_910_);
return v___x_912_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go(lean_object* v_i_913_, lean_object* v_e_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
lean_object* v___x_925_; uint8_t v___x_926_; 
v___x_925_ = lean_unsigned_to_nat(0u);
v___x_926_ = lean_nat_dec_eq(v_i_913_, v___x_925_);
if (v___x_926_ == 0)
{
if (lean_ptr_tag(v_e_914_) == 5)
{
lean_object* v_fn_927_; lean_object* v_arg_928_; uint8_t v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___y_932_; uint8_t v___y_933_; 
v_fn_927_ = lean_ctor_get(v_e_914_, 0);
lean_inc_ref_n(v_fn_927_, 2);
v_arg_928_ = lean_ctor_get(v_e_914_, 1);
lean_inc_ref(v_arg_928_);
lean_dec_ref_known(v_e_914_, 2);
v___x_929_ = 1;
v___x_930_ = lean_unsigned_to_nat(1u);
v___x_931_ = lean_nat_sub(v_i_913_, v___x_930_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go(v___x_931_, v_fn_927_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
lean_object* v_fst_934_; lean_object* v_snd_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_1072_; 
v_fst_934_ = lean_ctor_get(v___y_932_, 0);
v_snd_935_ = lean_ctor_get(v___y_932_, 1);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___y_932_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_937_ = v___y_932_;
v_isShared_938_ = v_isSharedCheck_1072_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_snd_935_);
lean_inc(v_fst_934_);
lean_dec(v___y_932_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_1072_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_939_; 
lean_inc_ref(v_arg_928_);
v___x_939_ = lean_sym_simp(v_arg_928_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
if (lean_ptr_tag(v___x_939_) == 0)
{
lean_object* v_a_940_; uint8_t v___y_942_; 
v_a_940_ = lean_ctor_get(v___x_939_, 0);
lean_inc(v_a_940_);
lean_dec_ref_known(v___x_939_, 1);
if (lean_obj_tag(v_fst_934_) == 0)
{
lean_dec(v_snd_935_);
if (lean_obj_tag(v_a_940_) == 0)
{
uint8_t v_contextDependent_949_; 
lean_dec(v___x_931_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_contextDependent_949_ = lean_ctor_get_uint8(v_fst_934_, 1);
lean_dec_ref_known(v_fst_934_, 0);
if (v_contextDependent_949_ == 0)
{
uint8_t v_contextDependent_950_; 
v_contextDependent_950_ = lean_ctor_get_uint8(v_a_940_, 1);
lean_dec_ref_known(v_a_940_, 0);
v___y_942_ = v_contextDependent_950_;
goto v___jp_941_;
}
else
{
lean_dec_ref_known(v_a_940_, 0);
v___y_942_ = v___x_929_;
goto v___jp_941_;
}
}
else
{
uint8_t v_contextDependent_951_; lean_object* v_e_x27_952_; lean_object* v_proof_953_; uint8_t v_contextDependent_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_991_; 
lean_del_object(v___x_937_);
v_contextDependent_951_ = lean_ctor_get_uint8(v_fst_934_, 1);
lean_dec_ref_known(v_fst_934_, 0);
v_e_x27_952_ = lean_ctor_get(v_a_940_, 0);
v_proof_953_ = lean_ctor_get(v_a_940_, 1);
v_contextDependent_954_ = lean_ctor_get_uint8(v_a_940_, sizeof(void*)*2 + 1);
v_isSharedCheck_991_ = !lean_is_exclusive(v_a_940_);
if (v_isSharedCheck_991_ == 0)
{
v___x_956_ = v_a_940_;
v_isShared_957_ = v_isSharedCheck_991_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_proof_953_);
lean_inc(v_e_x27_952_);
lean_dec(v_a_940_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_991_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___y_958_; uint8_t v___y_959_; 
lean_inc_ref(v_fn_927_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_getFnType(v_fn_927_, v___x_931_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_958_ = _res.v0;
v___y_959_ = _res.v1;
}
lean_dec(v___x_931_);
if (v___y_959_ == 0)
{
lean_object* v___y_960_; uint8_t v___y_961_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(v___y_958_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
if (lean_obj_tag(v___y_960_) == 7)
{
lean_object* v_binderType_962_; lean_object* v_body_963_; lean_object* v___y_964_; uint8_t v___y_965_; 
v_binderType_962_ = lean_ctor_get(v___y_960_, 1);
lean_inc_ref(v_binderType_962_);
v_body_963_ = lean_ctor_get(v___y_960_, 2);
lean_inc_ref(v_body_963_);
lean_dec_ref_known(v___y_960_, 3);
lean_inc_ref(v_e_x27_952_);
lean_inc_ref(v_fn_927_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(v_fn_927_, v_e_x27_952_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (v___y_965_ == 0)
{
lean_object* v___y_966_; uint8_t v___y_967_; 
lean_inc_ref(v_binderType_962_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_962_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_966_ = _res.v0;
v___y_967_ = _res.v1;
}
if (v___y_967_ == 0)
{
lean_object* v___y_968_; uint8_t v___y_969_; 
lean_inc_ref(v_body_963_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_963_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_968_ = _res.v0;
v___y_969_ = _res.v1;
}
if (v___y_969_ == 0)
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; uint8_t v___y_977_; 
v___x_970_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__1));
v___x_971_ = lean_box(0);
v___x_972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_972_, 0, v___y_968_);
lean_ctor_set(v___x_972_, 1, v___x_971_);
v___x_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_973_, 0, v___y_966_);
lean_ctor_set(v___x_973_, 1, v___x_972_);
v___x_974_ = l_Lean_mkConst(v___x_970_, v___x_973_);
lean_inc_ref(v_body_963_);
v___x_975_ = l_Lean_mkApp6(v___x_974_, v_binderType_962_, v_body_963_, v_arg_928_, v_e_x27_952_, v_fn_927_, v_proof_953_);
if (v_contextDependent_951_ == 0)
{
v___y_977_ = v_contextDependent_954_;
goto v___jp_976_;
}
else
{
v___y_977_ = v___x_929_;
goto v___jp_976_;
}
v___jp_976_:
{
lean_object* v___x_979_; 
if (v_isShared_957_ == 0)
{
lean_ctor_set(v___x_956_, 1, v___x_975_);
lean_ctor_set(v___x_956_, 0, v___y_964_);
v___x_979_ = v___x_956_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v___y_964_);
lean_ctor_set(v_reuseFailAlloc_982_, 1, v___x_975_);
v___x_979_ = v_reuseFailAlloc_982_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_980_; uint8_t v_tag_981_; 
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*2, v___x_926_);
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*2 + 1, v___y_977_);
v___x_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v_body_963_);
v_tag_981_ = 0;
struct lean_results_1 _res = {v___x_980_, v_tag_981_};
return _res;
}
}
}
else
{
uint8_t v_tag_983_; 
lean_dec(v___y_966_);
lean_dec(v___y_964_);
lean_dec_ref(v_body_963_);
lean_dec_ref(v_binderType_962_);
lean_del_object(v___x_956_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_e_x27_952_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_983_ = 1;
struct lean_results_1 _res = {v___y_968_, v_tag_983_};
return _res;
}
}
else
{
uint8_t v_tag_984_; 
lean_dec(v___y_964_);
lean_dec_ref(v_body_963_);
lean_dec_ref(v_binderType_962_);
lean_del_object(v___x_956_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_e_x27_952_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_984_ = 1;
struct lean_results_1 _res = {v___y_966_, v_tag_984_};
return _res;
}
}
else
{
uint8_t v_tag_985_; 
lean_dec_ref(v_body_963_);
lean_dec_ref(v_binderType_962_);
lean_del_object(v___x_956_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_e_x27_952_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___y_964_, v_tag_985_};
return _res;
}
}
else
{
lean_object* v___x_986_; 
lean_dec(v___y_960_);
lean_del_object(v___x_956_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_e_x27_952_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v___x_986_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__4, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__4);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(v___x_986_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
}
else
{
uint8_t v_tag_989_; 
lean_del_object(v___x_956_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_e_x27_952_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_989_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_989_};
return _res;
}
}
else
{
uint8_t v_tag_990_; 
lean_del_object(v___x_956_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_e_x27_952_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_990_ = 1;
struct lean_results_1 _res = {v___y_958_, v_tag_990_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_937_);
lean_dec(v___x_931_);
if (lean_obj_tag(v_a_940_) == 0)
{
lean_object* v_e_x27_992_; lean_object* v_proof_993_; uint8_t v_contextDependent_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1029_; 
v_e_x27_992_ = lean_ctor_get(v_fst_934_, 0);
v_proof_993_ = lean_ctor_get(v_fst_934_, 1);
v_contextDependent_994_ = lean_ctor_get_uint8(v_fst_934_, sizeof(void*)*2 + 1);
v_isSharedCheck_1029_ = !lean_is_exclusive(v_fst_934_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_996_ = v_fst_934_;
v_isShared_997_ = v_isSharedCheck_1029_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_proof_993_);
lean_inc(v_e_x27_992_);
lean_dec(v_fst_934_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1029_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
uint8_t v_contextDependent_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
v_contextDependent_998_ = lean_ctor_get_uint8(v_a_940_, 1);
lean_dec_ref_known(v_a_940_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(v_snd_935_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
if (lean_obj_tag(v___y_999_) == 7)
{
lean_object* v_binderType_1001_; lean_object* v_body_1002_; lean_object* v___y_1003_; uint8_t v___y_1004_; 
v_binderType_1001_ = lean_ctor_get(v___y_999_, 1);
lean_inc_ref(v_binderType_1001_);
v_body_1002_ = lean_ctor_get(v___y_999_, 2);
lean_inc_ref(v_body_1002_);
lean_dec_ref_known(v___y_999_, 3);
lean_inc_ref(v_arg_928_);
lean_inc_ref(v_e_x27_992_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(v_e_x27_992_, v_arg_928_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1003_ = _res.v0;
v___y_1004_ = _res.v1;
}
if (v___y_1004_ == 0)
{
lean_object* v___y_1005_; uint8_t v___y_1006_; 
lean_inc_ref(v_binderType_1001_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1001_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
lean_object* v___y_1007_; uint8_t v___y_1008_; 
lean_inc_ref(v_body_1002_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1002_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1007_ = _res.v0;
v___y_1008_ = _res.v1;
}
if (v___y_1008_ == 0)
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; uint8_t v___y_1016_; 
v___x_1009_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__3));
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___y_1007_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___y_1005_);
lean_ctor_set(v___x_1012_, 1, v___x_1011_);
v___x_1013_ = l_Lean_mkConst(v___x_1009_, v___x_1012_);
lean_inc_ref(v_body_1002_);
v___x_1014_ = l_Lean_mkApp6(v___x_1013_, v_binderType_1001_, v_body_1002_, v_fn_927_, v_e_x27_992_, v_proof_993_, v_arg_928_);
if (v_contextDependent_994_ == 0)
{
v___y_1016_ = v_contextDependent_998_;
goto v___jp_1015_;
}
else
{
v___y_1016_ = v___x_929_;
goto v___jp_1015_;
}
v___jp_1015_:
{
lean_object* v___x_1018_; 
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 1, v___x_1014_);
lean_ctor_set(v___x_996_, 0, v___y_1003_);
v___x_1018_ = v___x_996_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___y_1003_);
lean_ctor_set(v_reuseFailAlloc_1021_, 1, v___x_1014_);
v___x_1018_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1019_; uint8_t v_tag_1020_; 
lean_ctor_set_uint8(v___x_1018_, sizeof(void*)*2, v___x_926_);
lean_ctor_set_uint8(v___x_1018_, sizeof(void*)*2 + 1, v___y_1016_);
v___x_1019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1018_);
lean_ctor_set(v___x_1019_, 1, v_body_1002_);
v_tag_1020_ = 0;
struct lean_results_1 _res = {v___x_1019_, v_tag_1020_};
return _res;
}
}
}
else
{
uint8_t v_tag_1022_; 
lean_dec(v___y_1005_);
lean_dec(v___y_1003_);
lean_dec_ref(v_body_1002_);
lean_dec_ref(v_binderType_1001_);
lean_del_object(v___x_996_);
lean_dec_ref(v_proof_993_);
lean_dec_ref(v_e_x27_992_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1022_ = 1;
struct lean_results_1 _res = {v___y_1007_, v_tag_1022_};
return _res;
}
}
else
{
uint8_t v_tag_1023_; 
lean_dec(v___y_1003_);
lean_dec_ref(v_body_1002_);
lean_dec_ref(v_binderType_1001_);
lean_del_object(v___x_996_);
lean_dec_ref(v_proof_993_);
lean_dec_ref(v_e_x27_992_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1023_ = 1;
struct lean_results_1 _res = {v___y_1005_, v_tag_1023_};
return _res;
}
}
else
{
uint8_t v_tag_1024_; 
lean_dec_ref(v_body_1002_);
lean_dec_ref(v_binderType_1001_);
lean_del_object(v___x_996_);
lean_dec_ref(v_proof_993_);
lean_dec_ref(v_e_x27_992_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1003_, v_tag_1024_};
return _res;
}
}
else
{
lean_object* v___x_1025_; 
lean_dec(v___y_999_);
lean_del_object(v___x_996_);
lean_dec_ref(v_proof_993_);
lean_dec_ref(v_e_x27_992_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v___x_1025_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__5, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__5_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__5);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(v___x_1025_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
}
else
{
uint8_t v_tag_1028_; 
lean_del_object(v___x_996_);
lean_dec_ref(v_proof_993_);
lean_dec_ref(v_e_x27_992_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1028_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1030_; lean_object* v_proof_1031_; uint8_t v_contextDependent_1032_; lean_object* v_e_x27_1033_; lean_object* v_proof_1034_; uint8_t v_contextDependent_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1069_; 
v_e_x27_1030_ = lean_ctor_get(v_fst_934_, 0);
lean_inc_ref(v_e_x27_1030_);
v_proof_1031_ = lean_ctor_get(v_fst_934_, 1);
lean_inc_ref(v_proof_1031_);
v_contextDependent_1032_ = lean_ctor_get_uint8(v_fst_934_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_934_, 2);
v_e_x27_1033_ = lean_ctor_get(v_a_940_, 0);
v_proof_1034_ = lean_ctor_get(v_a_940_, 1);
v_contextDependent_1035_ = lean_ctor_get_uint8(v_a_940_, sizeof(void*)*2 + 1);
v_isSharedCheck_1069_ = !lean_is_exclusive(v_a_940_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1037_ = v_a_940_;
v_isShared_1038_ = v_isSharedCheck_1069_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_proof_1034_);
lean_inc(v_e_x27_1033_);
lean_dec(v_a_940_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1069_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___y_1039_; uint8_t v___y_1040_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_whnfToForall(v_snd_935_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1039_ = _res.v0;
v___y_1040_ = _res.v1;
}
if (v___y_1040_ == 0)
{
if (lean_obj_tag(v___y_1039_) == 7)
{
lean_object* v_binderType_1041_; lean_object* v_body_1042_; lean_object* v___y_1043_; uint8_t v___y_1044_; 
v_binderType_1041_ = lean_ctor_get(v___y_1039_, 1);
lean_inc_ref(v_binderType_1041_);
v_body_1042_ = lean_ctor_get(v___y_1039_, 2);
lean_inc_ref(v_body_1042_);
lean_dec_ref_known(v___y_1039_, 3);
lean_inc_ref(v_e_x27_1033_);
lean_inc_ref(v_e_x27_1030_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__0___redArg(v_e_x27_1030_, v_e_x27_1033_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1043_ = _res.v0;
v___y_1044_ = _res.v1;
}
if (v___y_1044_ == 0)
{
lean_object* v___y_1045_; uint8_t v___y_1046_; 
lean_inc_ref(v_binderType_1041_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1041_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
lean_object* v___y_1047_; uint8_t v___y_1048_; 
lean_inc_ref(v_body_1042_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1042_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v___y_1056_; 
v___x_1049_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkCongr___redArg___closed__5));
v___x_1050_ = lean_box(0);
v___x_1051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___y_1047_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
v___x_1052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___y_1045_);
lean_ctor_set(v___x_1052_, 1, v___x_1051_);
v___x_1053_ = l_Lean_mkConst(v___x_1049_, v___x_1052_);
lean_inc_ref(v_body_1042_);
v___x_1054_ = l_Lean_mkApp8(v___x_1053_, v_binderType_1041_, v_body_1042_, v_fn_927_, v_e_x27_1030_, v_arg_928_, v_e_x27_1033_, v_proof_1031_, v_proof_1034_);
if (v_contextDependent_1032_ == 0)
{
v___y_1056_ = v_contextDependent_1035_;
goto v___jp_1055_;
}
else
{
v___y_1056_ = v___x_929_;
goto v___jp_1055_;
}
v___jp_1055_:
{
lean_object* v___x_1058_; 
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 1, v___x_1054_);
lean_ctor_set(v___x_1037_, 0, v___y_1043_);
v___x_1058_ = v___x_1037_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___y_1043_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v___x_1054_);
v___x_1058_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; uint8_t v_tag_1060_; 
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*2, v___x_926_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*2 + 1, v___y_1056_);
v___x_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
lean_ctor_set(v___x_1059_, 1, v_body_1042_);
v_tag_1060_ = 0;
struct lean_results_1 _res = {v___x_1059_, v_tag_1060_};
return _res;
}
}
}
else
{
uint8_t v_tag_1062_; 
lean_dec(v___y_1045_);
lean_dec(v___y_1043_);
lean_dec_ref(v_body_1042_);
lean_dec_ref(v_binderType_1041_);
lean_del_object(v___x_1037_);
lean_dec_ref(v_proof_1034_);
lean_dec_ref(v_e_x27_1033_);
lean_dec_ref(v_proof_1031_);
lean_dec_ref(v_e_x27_1030_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1062_ = 1;
struct lean_results_1 _res = {v___y_1047_, v_tag_1062_};
return _res;
}
}
else
{
uint8_t v_tag_1063_; 
lean_dec(v___y_1043_);
lean_dec_ref(v_body_1042_);
lean_dec_ref(v_binderType_1041_);
lean_del_object(v___x_1037_);
lean_dec_ref(v_proof_1034_);
lean_dec_ref(v_e_x27_1033_);
lean_dec_ref(v_proof_1031_);
lean_dec_ref(v_e_x27_1030_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1063_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1063_};
return _res;
}
}
else
{
uint8_t v_tag_1064_; 
lean_dec_ref(v_body_1042_);
lean_dec_ref(v_binderType_1041_);
lean_del_object(v___x_1037_);
lean_dec_ref(v_proof_1034_);
lean_dec_ref(v_e_x27_1033_);
lean_dec_ref(v_proof_1031_);
lean_dec_ref(v_e_x27_1030_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1064_ = 1;
struct lean_results_1 _res = {v___y_1043_, v_tag_1064_};
return _res;
}
}
else
{
lean_object* v___x_1065_; 
lean_dec(v___y_1039_);
lean_del_object(v___x_1037_);
lean_dec_ref(v_proof_1034_);
lean_dec_ref(v_e_x27_1033_);
lean_dec_ref(v_proof_1031_);
lean_dec_ref(v_e_x27_1030_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v___x_1065_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__6, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__6_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__6);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(v___x_1065_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
}
else
{
uint8_t v_tag_1068_; 
lean_del_object(v___x_1037_);
lean_dec_ref(v_proof_1034_);
lean_dec_ref(v_e_x27_1033_);
lean_dec_ref(v_proof_1031_);
lean_dec_ref(v_e_x27_1030_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_tag_1068_ = 1;
struct lean_results_1 _res = {v___y_1039_, v_tag_1068_};
return _res;
}
}
}
}
v___jp_941_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v___x_943_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_942_);
v___x_944_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__2);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 1, v___x_944_);
lean_ctor_set(v___x_937_, 0, v___x_943_);
v___x_946_ = v___x_937_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_943_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v___x_944_);
v___x_946_ = v_reuseFailAlloc_948_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
uint8_t v_tag_947_; 
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
}
}
else
{
lean_object* v_a_1070_; uint8_t v_tag_1071_; 
lean_del_object(v___x_937_);
lean_dec(v_snd_935_);
lean_dec(v_fst_934_);
lean_dec(v___x_931_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
v_a_1070_ = lean_ctor_get(v___x_939_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v___x_939_, 1);
v_tag_1071_ = 1;
struct lean_results_1 _res = {v_a_1070_, v_tag_1071_};
return _res;
}
}
}
else
{
lean_dec(v___x_931_);
lean_dec_ref(v_arg_928_);
lean_dec_ref(v_fn_927_);
struct lean_results_1 _res = {v___y_932_, v___y_933_};
return _res;
}
}
else
{
lean_object* v___x_1073_; 
lean_dec_ref(v_e_914_);
v___x_1073_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__7, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__7);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go_spec__1(v___x_1073_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
}
}
else
{
lean_object* v___x_1076_; uint8_t v_tag_1077_; 
lean_dec_ref(v_e_914_);
v___x_1076_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__9, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__9_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__9);
v_tag_1077_ = 0;
struct lean_results_1 _res = {v___x_1076_, v_tag_1077_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___boxed(lean_object* v_i_1078_, lean_object* v_e_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go(v_i_1078_, v_e_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_);
v_res_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1090_, 0, _res.v0);
}
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec(v_i_1078_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main(lean_object* v_n_1091_, lean_object* v_e_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v___y_1103_; uint8_t v___y_1104_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go(v_n_1091_, v_e_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v_fst_1105_; uint8_t v_tag_1106_; 
v_fst_1105_ = lean_ctor_get(v___y_1103_, 0);
lean_inc(v_fst_1105_);
lean_dec(v___y_1103_);
v_tag_1106_ = 0;
struct lean_results_1 _res = {v_fst_1105_, v_tag_1106_};
return _res;
}
else
{
uint8_t v_tag_1107_; 
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main___boxed(lean_object* v_n_1108_, lean_object* v_e_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main(v_n_1108_, v_e_1109_, v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec_ref(v_a_1113_);
lean_dec(v_a_1112_);
lean_dec_ref(v_a_1111_);
lean_dec(v_a_1110_);
lean_dec(v_n_1108_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpFixedPrefix(lean_object* v_e_1121_, lean_object* v_prefixSize_1122_, lean_object* v_suffixSize_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v_numArgs_1134_; uint8_t v___x_1135_; 
v_numArgs_1134_ = l_Lean_Expr_getAppNumArgs(v_e_1121_);
v___x_1135_ = lean_nat_dec_le(v_numArgs_1134_, v_prefixSize_1122_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; uint8_t v___x_1137_; 
v___x_1136_ = lean_nat_add(v_prefixSize_1122_, v_suffixSize_1123_);
v___x_1137_ = lean_nat_dec_lt(v___x_1136_, v_numArgs_1134_);
lean_dec(v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v___y_1139_; uint8_t v___y_1140_; 
lean_dec(v_suffixSize_1123_);
v___x_1138_ = lean_nat_sub(v_numArgs_1134_, v_prefixSize_1122_);
lean_dec(v_numArgs_1134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main(v___x_1138_, v_e_1121_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
v___y_1139_ = _res.v0;
v___y_1140_ = _res.v1;
}
lean_dec(v___x_1138_);
struct lean_results_1 _res = {v___y_1139_, v___y_1140_};
return _res;
}
else
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___y_1144_; uint8_t v___y_1145_; 
v___x_1141_ = lean_nat_sub(v_numArgs_1134_, v_prefixSize_1122_);
lean_dec(v_numArgs_1134_);
v___x_1142_ = lean_nat_sub(v___x_1141_, v_suffixSize_1123_);
lean_dec(v___x_1141_);
v___x_1143_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_main___boxed), 12, 1);
lean_closure_set(v___x_1143_, 0, v_suffixSize_1123_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v___x_1143_, v_e_1121_, v___x_1142_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
lean_dec(v___x_1142_);
struct lean_results_1 _res = {v___y_1144_, v___y_1145_};
return _res;
}
}
else
{
lean_object* v___x_1146_; uint8_t v_tag_1147_; 
lean_dec(v_numArgs_1134_);
lean_dec(v_suffixSize_1123_);
lean_dec_ref(v_e_1121_);
v___x_1146_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v_tag_1147_ = 0;
struct lean_results_1 _res = {v___x_1146_, v_tag_1147_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpFixedPrefix___boxed(lean_object* v_e_1148_, lean_object* v_prefixSize_1149_, lean_object* v_suffixSize_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_){
_start:
{
lean_object* v_res_1161_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpFixedPrefix(v_e_1148_, v_prefixSize_1149_, v_suffixSize_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_);
v_res_1161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1161_, 0, _res.v0);
}
lean_dec(v_a_1159_);
lean_dec_ref(v_a_1158_);
lean_dec(v_a_1157_);
lean_dec_ref(v_a_1156_);
lean_dec(v_a_1155_);
lean_dec_ref(v_a_1154_);
lean_dec(v_a_1153_);
lean_dec_ref(v_a_1152_);
lean_dec(v_a_1151_);
lean_dec(v_prefixSize_1149_);
return v_res_1161_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1163_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_1164_ = lean_unsigned_to_nat(13u);
v___x_1165_ = lean_unsigned_to_nat(325u);
v___x_1166_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__0));
v___x_1167_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_1168_ = l_mkPanicMessageWithDecl(v___x_1167_, v___x_1166_, v___x_1165_, v___x_1164_, v___x_1163_);
return v___x_1168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(lean_object* v_rewritable_1169_, lean_object* v_i_1170_, lean_object* v_e_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_){
_start:
{
lean_object* v___x_1182_; uint8_t v___x_1183_; 
v___x_1182_ = lean_unsigned_to_nat(0u);
v___x_1183_ = lean_nat_dec_eq(v_i_1170_, v___x_1182_);
if (v___x_1183_ == 0)
{
if (lean_ptr_tag(v_e_1171_) == 5)
{
lean_object* v_fn_1184_; lean_object* v_arg_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___y_1188_; uint8_t v___y_1189_; 
v_fn_1184_ = lean_ctor_get(v_e_1171_, 0);
lean_inc_ref_n(v_fn_1184_, 2);
v_arg_1185_ = lean_ctor_get(v_e_1171_, 1);
lean_inc_ref(v_arg_1185_);
v___x_1186_ = lean_unsigned_to_nat(1u);
v___x_1187_ = lean_nat_sub(v_i_1170_, v___x_1186_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(v_rewritable_1169_, v___x_1187_, v_fn_1184_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_);
v___y_1188_ = _res.v0;
v___y_1189_ = _res.v1;
}
if (v___y_1189_ == 0)
{
lean_object* v___x_1190_; uint8_t v___x_1191_; 
v___x_1190_ = lean_array_fget_borrowed(v_rewritable_1169_, v___x_1187_);
lean_dec(v___x_1187_);
v___x_1191_ = lean_unbox(v___x_1190_);
if (v___x_1191_ == 0)
{
if (lean_obj_tag(v___y_1188_) == 0)
{
uint8_t v_contextDependent_1192_; lean_object* v___x_1193_; uint8_t v_tag_1194_; 
lean_dec_ref(v_arg_1185_);
lean_dec_ref(v_fn_1184_);
lean_dec_ref_known(v_e_1171_, 2);
v_contextDependent_1192_ = lean_ctor_get_uint8(v___y_1188_, 1);
lean_dec_ref_known(v___y_1188_, 0);
v___x_1193_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_1192_);
v_tag_1194_ = 0;
struct lean_results_1 _res = {v___x_1193_, v_tag_1194_};
return _res;
}
else
{
lean_object* v_e_x27_1195_; lean_object* v_proof_1196_; uint8_t v_contextDependent_1197_; uint8_t v___x_1198_; 
v_e_x27_1195_ = lean_ctor_get(v___y_1188_, 0);
lean_inc_ref(v_e_x27_1195_);
v_proof_1196_ = lean_ctor_get(v___y_1188_, 1);
lean_inc_ref(v_proof_1196_);
v_contextDependent_1197_ = lean_ctor_get_uint8(v___y_1188_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_1188_, 2);
v___x_1198_ = lean_unbox(v___x_1190_);
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_1171_, v_fn_1184_, v_arg_1185_, v_e_x27_1195_, v_proof_1196_, v___x_1198_, v_contextDependent_1197_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_);
}
}
else
{
lean_object* v___x_1201_; 
lean_inc_ref(v_arg_1185_);
v___x_1201_ = lean_sym_simp(v_arg_1185_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_);
if (lean_ptr_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_a_1202_);
lean_dec_ref_known(v___x_1201_, 1);
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_1171_, v_fn_1184_, v_arg_1185_, v___y_1188_, v_a_1202_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_);
}
else
{
lean_dec(v___y_1188_);
lean_dec_ref(v_arg_1185_);
lean_dec_ref_known(v_e_1171_, 2);
lean_dec_ref(v_fn_1184_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1201_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1201_);
lean_dec_ref(v___x_1201_);
return _res;
}
}
}
else
{
lean_dec(v___x_1187_);
lean_dec_ref(v_arg_1185_);
lean_dec_ref(v_fn_1184_);
lean_dec_ref_known(v_e_1171_, 2);
struct lean_results_1 _res = {v___y_1188_, v___y_1189_};
return _res;
}
}
else
{
lean_object* v___x_1205_; 
lean_dec_ref(v_e_1171_);
v___x_1205_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__1, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_1205_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_);
}
}
else
{
lean_object* v___x_1208_; uint8_t v_tag_1209_; 
lean_dec_ref(v_e_1171_);
v___x_1208_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v_tag_1209_ = 0;
struct lean_results_1 _res = {v___x_1208_, v_tag_1209_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg___boxed(lean_object* v_rewritable_1210_, lean_object* v_i_1211_, lean_object* v_e_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v_res_1223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(v_rewritable_1210_, v_i_1211_, v_e_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_);
v_res_1223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1223_, 0, _res.v0);
}
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
lean_dec(v_a_1219_);
lean_dec_ref(v_a_1218_);
lean_dec(v_a_1217_);
lean_dec_ref(v_a_1216_);
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec(v_a_1213_);
lean_dec(v_i_1211_);
lean_dec_ref(v_rewritable_1210_);
return v_res_1223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go(lean_object* v_rewritable_1224_, lean_object* v_i_1225_, lean_object* v_e_1226_, lean_object* v_h_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(v_rewritable_1224_, v_i_1225_, v_e_1226_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___boxed(lean_object* v_rewritable_1240_, lean_object* v_i_1241_, lean_object* v_e_1242_, lean_object* v_h_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
lean_object* v_res_1254_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go(v_rewritable_1240_, v_i_1241_, v_e_1242_, v_h_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_);
v_res_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1254_, 0, _res.v0);
}
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec_ref(v_a_1245_);
lean_dec(v_a_1244_);
lean_dec(v_i_1241_);
lean_dec_ref(v_rewritable_1240_);
return v_res_1254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpInterlaced___lam__0(lean_object* v_rewritable_1255_, lean_object* v___x_1256_, lean_object* v_x_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(v_rewritable_1255_, v___x_1256_, v_x_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpInterlaced___lam__0___boxed(lean_object* v_rewritable_1270_, lean_object* v___x_1271_, lean_object* v_x_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpInterlaced___lam__0(v_rewritable_1270_, v___x_1271_, v_x_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec(v___x_1271_);
lean_dec_ref(v_rewritable_1270_);
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpInterlaced(lean_object* v_e_1284_, lean_object* v_rewritable_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_numArgs_1296_; lean_object* v___x_1297_; uint8_t v___x_1298_; 
v_numArgs_1296_ = l_Lean_Expr_getAppNumArgs(v_e_1284_);
v___x_1297_ = lean_unsigned_to_nat(0u);
v___x_1298_ = lean_nat_dec_eq(v_numArgs_1296_, v___x_1297_);
if (v___x_1298_ == 0)
{
lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1299_ = lean_array_get_size(v_rewritable_1285_);
v___x_1300_ = lean_nat_dec_lt(v___x_1299_, v_numArgs_1296_);
if (v___x_1300_ == 0)
{
lean_object* v___y_1301_; uint8_t v___y_1302_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpInterlaced_go___redArg(v_rewritable_1285_, v_numArgs_1296_, v_e_1284_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
lean_dec(v_numArgs_1296_);
lean_dec_ref(v_rewritable_1285_);
struct lean_results_1 _res = {v___y_1301_, v___y_1302_};
return _res;
}
else
{
lean_object* v___f_1303_; lean_object* v___x_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
v___f_1303_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simpInterlaced___lam__0___boxed), 13, 2);
lean_closure_set(v___f_1303_, 0, v_rewritable_1285_);
lean_closure_set(v___f_1303_, 1, v___x_1299_);
v___x_1304_ = lean_nat_sub(v_numArgs_1296_, v___x_1299_);
lean_dec(v_numArgs_1296_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v___f_1303_, v_e_1284_, v___x_1304_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
lean_dec(v___x_1304_);
struct lean_results_1 _res = {v___y_1305_, v___y_1306_};
return _res;
}
}
else
{
lean_object* v___x_1307_; uint8_t v_tag_1308_; 
lean_dec(v_numArgs_1296_);
lean_dec_ref(v_rewritable_1285_);
lean_dec_ref(v_e_1284_);
v___x_1307_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v_tag_1308_ = 0;
struct lean_results_1 _res = {v___x_1307_, v_tag_1308_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpInterlaced___boxed(lean_object* v_e_1309_, lean_object* v_rewritable_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpInterlaced(v_e_1309_, v_rewritable_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v_res_1321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1321_, 0, _res.v0);
}
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec_ref(v_a_1316_);
lean_dec(v_a_1315_);
lean_dec_ref(v_a_1314_);
lean_dec(v_a_1313_);
lean_dec_ref(v_a_1312_);
lean_dec(v_a_1311_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_pushResult(lean_object* v_argResults_1322_, lean_object* v_numEqs_1323_, lean_object* v_result_1324_){
_start:
{
if (lean_ptr_tag(v_result_1324_) == 0)
{
lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v___x_1327_; 
lean_dec(v_numEqs_1323_);
v___x_1325_ = lean_unsigned_to_nat(0u);
v___x_1326_ = lean_array_get_size(v_argResults_1322_);
v___x_1327_ = lean_nat_dec_lt(v___x_1325_, v___x_1326_);
if (v___x_1327_ == 0)
{
lean_dec_ref_known(v_result_1324_, 0);
return v_argResults_1322_;
}
else
{
lean_object* v___x_1328_; 
v___x_1328_ = lean_array_push(v_argResults_1322_, v_result_1324_);
return v___x_1328_;
}
}
else
{
lean_object* v___x_1329_; uint8_t v___x_1330_; 
v___x_1329_ = lean_array_get_size(v_argResults_1322_);
v___x_1330_ = lean_nat_dec_lt(v___x_1329_, v_numEqs_1323_);
if (v___x_1330_ == 0)
{
lean_object* v___x_1331_; 
lean_dec(v_numEqs_1323_);
v___x_1331_ = lean_array_push(v_argResults_1322_, v_result_1324_);
return v___x_1331_;
}
else
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
lean_dec_ref(v_argResults_1322_);
v___x_1332_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v___x_1333_ = lean_mk_array(v_numEqs_1323_, v___x_1332_);
v___x_1334_ = lean_array_push(v___x_1333_, v_result_1324_);
return v___x_1334_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__1(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1336_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_1337_ = lean_unsigned_to_nat(13u);
v___x_1338_ = lean_unsigned_to_nat(461u);
v___x_1339_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__0));
v___x_1340_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_1341_ = l_mkPanicMessageWithDecl(v___x_1340_, v___x_1339_, v___x_1338_, v___x_1337_, v___x_1336_);
return v___x_1341_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs(lean_object* v_argKinds_1342_, lean_object* v_mkNonRflResult_1343_, lean_object* v_e_1344_, lean_object* v_i_1345_, lean_object* v_numEqs_1346_, lean_object* v_argResults_1347_, uint8_t v_anyCD_1348_, uint8_t v_hasInst_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_){
_start:
{
if (lean_ptr_tag(v_e_1344_) == 5)
{
lean_object* v_fn_1360_; lean_object* v_arg_1361_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; lean_object* v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; uint8_t v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; uint8_t v___x_1379_; 
v_fn_1360_ = lean_ctor_get(v_e_1344_, 0);
lean_inc_ref(v_fn_1360_);
v_arg_1361_ = lean_ctor_get(v_e_1344_, 1);
lean_inc_ref(v_arg_1361_);
lean_dec_ref_known(v_e_1344_, 2);
v___x_1376_ = 0;
v___x_1377_ = lean_box(v___x_1376_);
v___x_1378_ = lean_array_get(v___x_1377_, v_argKinds_1342_, v_i_1345_);
lean_dec(v___x_1377_);
v___x_1379_ = lean_unbox(v___x_1378_);
lean_dec(v___x_1378_);
switch(v___x_1379_)
{
case 5:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; 
lean_dec_ref(v_arg_1361_);
v___x_1380_ = lean_unsigned_to_nat(1u);
v___x_1381_ = lean_nat_sub(v_i_1345_, v___x_1380_);
lean_dec(v_i_1345_);
v___x_1382_ = 1;
v_e_1344_ = v_fn_1360_;
v_i_1345_ = v___x_1381_;
v_hasInst_1349_ = v___x_1382_;
goto _start;
}
case 0:
{
lean_dec_ref(v_arg_1361_);
v___y_1363_ = v_a_1350_;
v___y_1364_ = v_a_1351_;
v___y_1365_ = v_a_1352_;
v___y_1366_ = v_a_1353_;
v___y_1367_ = v_a_1354_;
v___y_1368_ = v_a_1355_;
v___y_1369_ = v_a_1356_;
v___y_1370_ = v_a_1357_;
v___y_1371_ = v_a_1358_;
goto v___jp_1362_;
}
case 3:
{
lean_dec_ref(v_arg_1361_);
v___y_1363_ = v_a_1350_;
v___y_1364_ = v_a_1351_;
v___y_1365_ = v_a_1352_;
v___y_1366_ = v_a_1353_;
v___y_1367_ = v_a_1354_;
v___y_1368_ = v_a_1355_;
v___y_1369_ = v_a_1356_;
v___y_1370_ = v_a_1357_;
v___y_1371_ = v_a_1358_;
goto v___jp_1362_;
}
case 2:
{
lean_object* v___x_1385_; 
v___x_1385_ = lean_sym_simp(v_arg_1361_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
if (lean_ptr_tag(v___x_1385_) == 0)
{
lean_object* v_a_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v_a_1386_ = lean_ctor_get(v___x_1385_, 0);
lean_inc_n(v_a_1386_, 2);
lean_dec_ref_known(v___x_1385_, 1);
v___x_1387_ = lean_unsigned_to_nat(1u);
v___x_1388_ = lean_nat_sub(v_i_1345_, v___x_1387_);
lean_dec(v_i_1345_);
v___x_1389_ = lean_nat_add(v_numEqs_1346_, v___x_1387_);
v___x_1390_ = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_pushResult(v_argResults_1347_, v_numEqs_1346_, v_a_1386_);
if (v_anyCD_1348_ == 0)
{
if (lean_obj_tag(v_a_1386_) == 0)
{
uint8_t v_contextDependent_1391_; 
v_contextDependent_1391_ = lean_ctor_get_uint8(v_a_1386_, 1);
lean_dec_ref_known(v_a_1386_, 0);
v_e_1344_ = v_fn_1360_;
v_i_1345_ = v___x_1388_;
v_numEqs_1346_ = v___x_1389_;
v_argResults_1347_ = v___x_1390_;
v_anyCD_1348_ = v_contextDependent_1391_;
goto _start;
}
else
{
uint8_t v_contextDependent_1394_; 
v_contextDependent_1394_ = lean_ctor_get_uint8(v_a_1386_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1386_, 2);
v_e_1344_ = v_fn_1360_;
v_i_1345_ = v___x_1388_;
v_numEqs_1346_ = v___x_1389_;
v_argResults_1347_ = v___x_1390_;
v_anyCD_1348_ = v_contextDependent_1394_;
goto _start;
}
}
else
{
lean_dec(v_a_1386_);
v_e_1344_ = v_fn_1360_;
v_i_1345_ = v___x_1388_;
v_numEqs_1346_ = v___x_1389_;
v_argResults_1347_ = v___x_1390_;
goto _start;
}
}
else
{
lean_dec_ref(v_fn_1360_);
lean_dec_ref(v_argResults_1347_);
lean_dec(v_numEqs_1346_);
lean_dec(v_i_1345_);
lean_dec_ref(v_mkNonRflResult_1343_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1385_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1385_);
lean_dec_ref(v___x_1385_);
return _res;
}
}
default: 
{
lean_object* v___x_1399_; 
lean_dec_ref(v_arg_1361_);
lean_dec_ref(v_fn_1360_);
lean_dec_ref(v_argResults_1347_);
lean_dec(v_numEqs_1346_);
lean_dec(v_i_1345_);
lean_dec_ref(v_mkNonRflResult_1343_);
v___x_1399_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__1, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_1399_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
v___jp_1362_:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = lean_unsigned_to_nat(1u);
v___x_1373_ = lean_nat_sub(v_i_1345_, v___x_1372_);
lean_dec(v_i_1345_);
v_e_1344_ = v_fn_1360_;
v_i_1345_ = v___x_1373_;
v_a_1350_ = v___y_1363_;
v_a_1351_ = v___y_1364_;
v_a_1352_ = v___y_1365_;
v_a_1353_ = v___y_1366_;
v_a_1354_ = v___y_1367_;
v_a_1355_ = v___y_1368_;
v_a_1356_ = v___y_1369_;
v_a_1357_ = v___y_1370_;
v_a_1358_ = v___y_1371_;
goto _start;
}
}
else
{
lean_object* v___x_1402_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
lean_dec(v_numEqs_1346_);
lean_dec(v_i_1345_);
lean_dec_ref(v_e_1344_);
v___x_1402_ = lean_array_get_size(v_argResults_1347_);
v___x_1403_ = lean_unsigned_to_nat(0u);
v___x_1404_ = lean_nat_dec_eq(v___x_1402_, v___x_1403_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1405_ = l_Array_reverse___redArg(v_argResults_1347_);
v___x_1406_ = lean_box(v_hasInst_1349_);
lean_inc(v_a_1358_);
lean_inc_ref(v_a_1357_);
lean_inc(v_a_1356_);
lean_inc_ref(v_a_1355_);
lean_inc(v_a_1354_);
lean_inc_ref(v_a_1353_);
lean_inc(v_a_1352_);
lean_inc_ref(v_a_1351_);
lean_inc(v_a_1350_);
v___x_1407_ = lean_apply_12(v_mkNonRflResult_1343_, v___x_1405_, v___x_1406_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, lean_box(0));
if (lean_ptr_tag(v___x_1407_) == 0)
{
lean_object* v_a_1408_; 
v_a_1408_ = lean_ctor_get(v___x_1407_, 0);
lean_inc(v_a_1408_);
if (v_anyCD_1348_ == 0)
{
lean_dec(v_a_1408_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1407_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1407_);
lean_dec_ref(v___x_1407_);
return _res;
}
else
{
if (lean_obj_tag(v_a_1408_) == 0)
{
uint8_t v_contextDependent_1412_; 
v_contextDependent_1412_ = lean_ctor_get_uint8(v_a_1408_, 1);
if (v_contextDependent_1412_ == 0)
{
lean_dec_ref_known(v___x_1407_, 1);
goto v___jp_1409_;
}
else
{
lean_dec_ref_known(v_a_1408_, 0);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1407_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1407_);
lean_dec_ref(v___x_1407_);
return _res;
}
}
else
{
uint8_t v_contextDependent_1413_; 
v_contextDependent_1413_ = lean_ctor_get_uint8(v_a_1408_, sizeof(void*)*2 + 1);
if (v_contextDependent_1413_ == 0)
{
lean_dec_ref_known(v___x_1407_, 1);
goto v___jp_1409_;
}
else
{
lean_dec_ref_known(v_a_1408_, 2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1407_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1407_);
lean_dec_ref(v___x_1407_);
return _res;
}
}
}
v___jp_1409_:
{
lean_object* v___x_1410_; uint8_t v_tag_1411_; 
v___x_1410_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1408_);
v_tag_1411_ = 0;
struct lean_results_1 _res = {v___x_1410_, v_tag_1411_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1407_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1407_);
lean_dec_ref(v___x_1407_);
return _res;
}
}
else
{
lean_object* v___x_1414_; uint8_t v_tag_1415_; 
lean_dec_ref(v_argResults_1347_);
lean_dec_ref(v_mkNonRflResult_1343_);
v___x_1414_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_anyCD_1348_);
v_tag_1415_ = 0;
struct lean_results_1 _res = {v___x_1414_, v_tag_1415_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs___boxed(lean_object** _args){
lean_object* v_argKinds_1416_ = _args[0];
lean_object* v_mkNonRflResult_1417_ = _args[1];
lean_object* v_e_1418_ = _args[2];
lean_object* v_i_1419_ = _args[3];
lean_object* v_numEqs_1420_ = _args[4];
lean_object* v_argResults_1421_ = _args[5];
lean_object* v_anyCD_1422_ = _args[6];
lean_object* v_hasInst_1423_ = _args[7];
lean_object* v_a_1424_ = _args[8];
lean_object* v_a_1425_ = _args[9];
lean_object* v_a_1426_ = _args[10];
lean_object* v_a_1427_ = _args[11];
lean_object* v_a_1428_ = _args[12];
lean_object* v_a_1429_ = _args[13];
lean_object* v_a_1430_ = _args[14];
lean_object* v_a_1431_ = _args[15];
lean_object* v_a_1432_ = _args[16];
lean_object* v_a_1433_ = _args[17];
_start:
{
uint8_t v_anyCD_boxed_1434_; uint8_t v_hasInst_boxed_1435_; lean_object* v_res_1436_; 
v_anyCD_boxed_1434_ = lean_unbox(v_anyCD_1422_);
v_hasInst_boxed_1435_ = lean_unbox(v_hasInst_1423_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs(v_argKinds_1416_, v_mkNonRflResult_1417_, v_e_1418_, v_i_1419_, v_numEqs_1420_, v_argResults_1421_, v_anyCD_boxed_1434_, v_hasInst_boxed_1435_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_);
v_res_1436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1436_, 0, _res.v0);
}
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
lean_dec(v_a_1430_);
lean_dec_ref(v_a_1429_);
lean_dec(v_a_1428_);
lean_dec_ref(v_a_1427_);
lean_dec(v_a_1426_);
lean_dec_ref(v_a_1425_);
lean_dec(v_a_1424_);
lean_dec_ref(v_argKinds_1416_);
return v_res_1436_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__0(lean_object* v_msg_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_){
_start:
{
lean_object* v___x_1448_; lean_object* v___x_14024__overap_1449_; lean_object* v___x_1450_; 
v___x_1448_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0___closed__0);
v___x_14024__overap_1449_ = lean_panic_fn_borrowed(v___x_1448_, v_msg_1437_);
lean_inc(v___y_1446_);
lean_inc_ref(v___y_1445_);
lean_inc(v___y_1444_);
lean_inc_ref(v___y_1443_);
lean_inc(v___y_1442_);
lean_inc_ref(v___y_1441_);
lean_inc(v___y_1440_);
lean_inc_ref(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1450_ = lean_apply_10(v___x_14024__overap_1449_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1450_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1450_);
lean_dec_ref(v___x_1450_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__0___boxed(lean_object* v_msg_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__0(v_msg_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_);
v_res_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1462_, 0, _res.v0);
}
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
lean_dec(v___y_1454_);
lean_dec_ref(v___y_1453_);
lean_dec(v___y_1452_);
return v_res_1462_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__3(uint8_t v___x_1463_, lean_object* v_as_1464_, size_t v_i_1465_, size_t v_stop_1466_){
_start:
{
uint8_t v___x_1471_; 
v___x_1471_ = lean_usize_dec_eq(v_i_1465_, v_stop_1466_);
if (v___x_1471_ == 0)
{
lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1472_ = lean_array_uget_borrowed(v_as_1464_, v_i_1465_);
v___x_1473_ = lean_unbox(v___x_1472_);
if (v___x_1473_ == 3)
{
if (v___x_1463_ == 0)
{
goto v___jp_1467_;
}
else
{
return v___x_1463_;
}
}
else
{
goto v___jp_1467_;
}
}
else
{
uint8_t v___x_1474_; 
v___x_1474_ = 0;
return v___x_1474_;
}
v___jp_1467_:
{
size_t v___x_1468_; size_t v___x_1469_; 
v___x_1468_ = ((size_t)1ULL);
v___x_1469_ = lean_usize_add(v_i_1465_, v___x_1468_);
v_i_1465_ = v___x_1469_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__3___boxed(lean_object* v___x_1475_, lean_object* v_as_1476_, lean_object* v_i_1477_, lean_object* v_stop_1478_){
_start:
{
uint8_t v___x_15297__boxed_1479_; size_t v_i_boxed_1480_; size_t v_stop_boxed_1481_; uint8_t v_res_1482_; lean_object* v_r_1483_; 
v___x_15297__boxed_1479_ = lean_unbox(v___x_1475_);
v_i_boxed_1480_ = lean_unbox_usize(v_i_1477_);
lean_dec(v_i_1477_);
v_stop_boxed_1481_ = lean_unbox_usize(v_stop_1478_);
lean_dec(v_stop_1478_);
v_res_1482_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__3(v___x_15297__boxed_1479_, v_as_1476_, v_i_boxed_1480_, v_stop_boxed_1481_);
lean_dec_ref(v_as_1476_);
v_r_1483_ = lean_box(v_res_1482_);
return v_r_1483_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1485_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_1486_ = lean_unsigned_to_nat(13u);
v___x_1487_ = lean_unsigned_to_nat(434u);
v___x_1488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__0));
v___x_1489_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_1490_ = l_mkPanicMessageWithDecl(v___x_1489_, v___x_1488_, v___x_1487_, v___x_1486_, v___x_1485_);
return v___x_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1(uint8_t v_hasInst_1491_, lean_object* v_argResults_1492_, lean_object* v_rhsVarMask_1493_, lean_object* v_as_1494_, size_t v_sz_1495_, size_t v_i_1496_, lean_object* v_b_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
lean_object* v_a_1509_; uint8_t v___x_1514_; 
v___x_1514_ = lean_usize_dec_lt(v_i_1496_, v_sz_1495_);
if (v___x_1514_ == 0)
{
uint8_t v_tag_1515_; 
v_tag_1515_ = 0;
struct lean_results_1 _res = {v_b_1497_, v_tag_1515_};
return _res;
}
else
{
lean_object* v_snd_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1726_; 
v_snd_1516_ = lean_ctor_get(v_b_1497_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_b_1497_);
if (v_isSharedCheck_1726_ == 0)
{
lean_object* v_unused_1727_; 
v_unused_1727_ = lean_ctor_get(v_b_1497_, 0);
lean_dec(v_unused_1727_);
v___x_1518_ = v_b_1497_;
v_isShared_1519_ = v_isSharedCheck_1726_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_snd_1516_);
lean_dec(v_b_1497_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1726_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v_snd_1520_; lean_object* v_snd_1521_; lean_object* v_snd_1522_; lean_object* v_snd_1523_; lean_object* v_snd_1524_; lean_object* v_fst_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1724_; 
v_snd_1520_ = lean_ctor_get(v_snd_1516_, 1);
lean_inc(v_snd_1520_);
v_snd_1521_ = lean_ctor_get(v_snd_1520_, 1);
lean_inc(v_snd_1521_);
v_snd_1522_ = lean_ctor_get(v_snd_1521_, 1);
lean_inc(v_snd_1522_);
v_snd_1523_ = lean_ctor_get(v_snd_1522_, 1);
lean_inc(v_snd_1523_);
v_snd_1524_ = lean_ctor_get(v_snd_1523_, 1);
lean_inc(v_snd_1524_);
v_fst_1525_ = lean_ctor_get(v_snd_1516_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_snd_1516_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; 
v_unused_1725_ = lean_ctor_get(v_snd_1516_, 1);
lean_dec(v_unused_1725_);
v___x_1527_ = v_snd_1516_;
v_isShared_1528_ = v_isSharedCheck_1724_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_fst_1525_);
lean_dec(v_snd_1516_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1724_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v_fst_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1722_; 
v_fst_1529_ = lean_ctor_get(v_snd_1520_, 0);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_snd_1520_);
if (v_isSharedCheck_1722_ == 0)
{
lean_object* v_unused_1723_; 
v_unused_1723_ = lean_ctor_get(v_snd_1520_, 1);
lean_dec(v_unused_1723_);
v___x_1531_ = v_snd_1520_;
v_isShared_1532_ = v_isSharedCheck_1722_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_fst_1529_);
lean_dec(v_snd_1520_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1722_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v_fst_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1720_; 
v_fst_1533_ = lean_ctor_get(v_snd_1521_, 0);
v_isSharedCheck_1720_ = !lean_is_exclusive(v_snd_1521_);
if (v_isSharedCheck_1720_ == 0)
{
lean_object* v_unused_1721_; 
v_unused_1721_ = lean_ctor_get(v_snd_1521_, 1);
lean_dec(v_unused_1721_);
v___x_1535_ = v_snd_1521_;
v_isShared_1536_ = v_isSharedCheck_1720_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_fst_1533_);
lean_dec(v_snd_1521_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1720_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v_fst_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1718_; 
v_fst_1537_ = lean_ctor_get(v_snd_1522_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v_snd_1522_);
if (v_isSharedCheck_1718_ == 0)
{
lean_object* v_unused_1719_; 
v_unused_1719_ = lean_ctor_get(v_snd_1522_, 1);
lean_dec(v_unused_1719_);
v___x_1539_ = v_snd_1522_;
v_isShared_1540_ = v_isSharedCheck_1718_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_fst_1537_);
lean_dec(v_snd_1522_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1718_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v_fst_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1716_; 
v_fst_1541_ = lean_ctor_get(v_snd_1523_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_snd_1523_);
if (v_isSharedCheck_1716_ == 0)
{
lean_object* v_unused_1717_; 
v_unused_1717_ = lean_ctor_get(v_snd_1523_, 1);
lean_dec(v_unused_1717_);
v___x_1543_ = v_snd_1523_;
v_isShared_1544_ = v_isSharedCheck_1716_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_fst_1541_);
lean_dec(v_snd_1523_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1716_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v_array_1545_; lean_object* v_start_1546_; lean_object* v_stop_1547_; lean_object* v___x_1548_; uint8_t v___x_1549_; 
v_array_1545_ = lean_ctor_get(v_snd_1524_, 0);
v_start_1546_ = lean_ctor_get(v_snd_1524_, 1);
v_stop_1547_ = lean_ctor_get(v_snd_1524_, 2);
v___x_1548_ = lean_box(0);
v___x_1549_ = lean_nat_dec_lt(v_start_1546_, v_stop_1547_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1551_; 
if (v_isShared_1544_ == 0)
{
v___x_1551_ = v___x_1543_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_fst_1541_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_snd_1524_);
v___x_1551_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1553_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v___x_1551_);
v___x_1553_ = v___x_1539_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_fst_1537_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v___x_1551_);
v___x_1553_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
lean_object* v___x_1555_; 
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 1, v___x_1553_);
v___x_1555_ = v___x_1535_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_fst_1533_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v___x_1553_);
v___x_1555_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
lean_object* v___x_1557_; 
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 1, v___x_1555_);
v___x_1557_ = v___x_1531_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v_fst_1529_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v___x_1555_);
v___x_1557_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
lean_object* v___x_1559_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v___x_1557_);
v___x_1559_ = v___x_1527_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_fst_1525_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v___x_1557_);
v___x_1559_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
lean_object* v___x_1561_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v___x_1559_);
lean_ctor_set(v___x_1518_, 0, v___x_1548_);
v___x_1561_ = v___x_1518_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v___x_1548_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
uint8_t v_tag_1562_; 
v_tag_1562_ = 0;
struct lean_results_1 _res = {v___x_1561_, v_tag_1562_};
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
lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1712_; 
lean_inc(v_stop_1547_);
lean_inc(v_start_1546_);
lean_inc_ref(v_array_1545_);
v_isSharedCheck_1712_ = !lean_is_exclusive(v_snd_1524_);
if (v_isSharedCheck_1712_ == 0)
{
lean_object* v_unused_1713_; lean_object* v_unused_1714_; lean_object* v_unused_1715_; 
v_unused_1713_ = lean_ctor_get(v_snd_1524_, 2);
lean_dec(v_unused_1713_);
v_unused_1714_ = lean_ctor_get(v_snd_1524_, 1);
lean_dec(v_unused_1714_);
v_unused_1715_ = lean_ctor_get(v_snd_1524_, 0);
lean_dec(v_unused_1715_);
v___x_1570_ = v_snd_1524_;
v_isShared_1571_ = v_isSharedCheck_1712_;
goto v_resetjp_1569_;
}
else
{
lean_dec(v_snd_1524_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1712_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v_a_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1577_; 
v_a_1572_ = lean_array_uget_borrowed(v_as_1494_, v_i_1496_);
v___x_1573_ = lean_array_fget(v_array_1545_, v_start_1546_);
v___x_1574_ = lean_unsigned_to_nat(1u);
v___x_1575_ = lean_nat_add(v_start_1546_, v___x_1574_);
lean_dec(v_start_1546_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v___x_1575_);
v___x_1577_ = v___x_1570_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_array_1545_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v___x_1575_);
lean_ctor_set(v_reuseFailAlloc_1711_, 2, v_stop_1547_);
v___x_1577_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v_proof_1620_; lean_object* v_subst_1621_; lean_object* v_substOld_1622_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v_h_1636_; uint8_t v___x_1641_; 
lean_inc(v_a_1572_);
v___x_1578_ = l_Lean_Expr_app___override(v_fst_1525_, v_a_1572_);
v___x_1579_ = l_Lean_Expr_bindingBody_x21(v_fst_1529_);
lean_dec(v_fst_1529_);
v___x_1641_ = lean_unbox(v___x_1573_);
lean_dec(v___x_1573_);
switch(v___x_1641_)
{
case 0:
{
goto v___jp_1580_;
}
case 3:
{
goto v___jp_1580_;
}
case 5:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v_instNew_1645_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
lean_del_object(v___x_1543_);
lean_del_object(v___x_1539_);
lean_del_object(v___x_1535_);
lean_del_object(v___x_1531_);
lean_del_object(v___x_1527_);
lean_del_object(v___x_1518_);
lean_inc_n(v_a_1572_, 2);
v___x_1642_ = lean_array_push(v_fst_1537_, v_a_1572_);
v___x_1643_ = lean_array_push(v_fst_1541_, v_a_1572_);
v___x_1656_ = l_Lean_Expr_bindingDomain_x21(v___x_1579_);
v___x_1657_ = lean_expr_instantiate_rev(v___x_1656_, v___x_1642_);
v___x_1658_ = lean_expr_instantiate_rev(v___x_1656_, v___x_1643_);
lean_dec_ref(v___x_1656_);
v___x_1659_ = lean_expr_eqv(v___x_1657_, v___x_1658_);
lean_dec_ref(v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v___y_1660_; uint8_t v___y_1661_; 
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_1657_, v___x_1548_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
if (v___y_1661_ == 0)
{
if (lean_obj_tag(v___y_1660_) == 1)
{
lean_object* v_a_1662_; 
v_a_1662_ = lean_ctor_get(v___y_1660_, 0);
lean_inc(v_a_1662_);
lean_dec_ref_known(v___y_1660_, 1);
v_instNew_1645_ = v_a_1662_;
goto v___jp_1644_;
}
else
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v_tag_1671_; 
lean_dec(v___y_1660_);
v___x_1663_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1663_, 0, v___x_1659_);
lean_ctor_set_uint8(v___x_1663_, 1, v___x_1659_);
v___x_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
v___x_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1643_);
lean_ctor_set(v___x_1665_, 1, v___x_1577_);
v___x_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1642_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v___x_1667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1667_, 0, v_fst_1533_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1579_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1578_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
v___x_1670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1664_);
lean_ctor_set(v___x_1670_, 1, v___x_1669_);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v___x_1670_, v_tag_1671_};
return _res;
}
}
else
{
uint8_t v_tag_1672_; 
lean_dec_ref(v___x_1643_);
lean_dec_ref(v___x_1642_);
lean_dec_ref(v___x_1579_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1577_);
lean_dec(v_fst_1533_);
v_tag_1672_ = 1;
struct lean_results_1 _res = {v___y_1660_, v_tag_1672_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1657_);
lean_inc(v_a_1572_);
v_instNew_1645_ = v_a_1572_;
goto v___jp_1644_;
}
v___jp_1644_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
lean_inc_ref_n(v_instNew_1645_, 2);
v___x_1646_ = l_Lean_Expr_app___override(v___x_1578_, v_instNew_1645_);
v___x_1647_ = lean_array_push(v___x_1642_, v_instNew_1645_);
v___x_1648_ = lean_array_push(v___x_1643_, v_instNew_1645_);
v___x_1649_ = l_Lean_Expr_bindingBody_x21(v___x_1579_);
lean_dec_ref(v___x_1579_);
v___x_1650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1648_);
lean_ctor_set(v___x_1650_, 1, v___x_1577_);
v___x_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1647_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
v___x_1652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1652_, 0, v_fst_1533_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1649_);
lean_ctor_set(v___x_1653_, 1, v___x_1652_);
v___x_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1646_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
v___x_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1548_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
v_a_1509_ = v___x_1655_;
goto v___jp_1508_;
}
}
case 2:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v_substOld_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; 
lean_del_object(v___x_1543_);
lean_del_object(v___x_1539_);
lean_del_object(v___x_1535_);
lean_del_object(v___x_1531_);
lean_del_object(v___x_1527_);
lean_del_object(v___x_1518_);
v___x_1673_ = l_Lean_Meta_Sym_Simp_instInhabitedResult_default;
lean_inc(v_a_1572_);
v___x_1674_ = lean_array_push(v_fst_1537_, v_a_1572_);
if (v_hasInst_1491_ == 0)
{
v_substOld_1676_ = v_fst_1541_;
v___y_1677_ = v___y_1501_;
v___y_1678_ = v___y_1502_;
v___y_1679_ = v___y_1503_;
v___y_1680_ = v___y_1504_;
v___y_1681_ = v___y_1505_;
v___y_1682_ = v___y_1506_;
goto v___jp_1675_;
}
else
{
lean_object* v___x_1700_; 
lean_inc(v_a_1572_);
v___x_1700_ = lean_array_push(v_fst_1541_, v_a_1572_);
v_substOld_1676_ = v___x_1700_;
v___y_1677_ = v___y_1501_;
v___y_1678_ = v___y_1502_;
v___y_1679_ = v___y_1503_;
v___y_1680_ = v___y_1504_;
v___y_1681_ = v___y_1505_;
v___y_1682_ = v___y_1506_;
goto v___jp_1675_;
}
v___jp_1675_:
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_array_get_borrowed(v___x_1673_, v_argResults_1492_, v_fst_1533_);
if (lean_obj_tag(v___x_1683_) == 0)
{
lean_object* v___y_1684_; uint8_t v___y_1685_; 
lean_inc(v_a_1572_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_a_1572_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
lean_inc_n(v___y_1684_, 2);
lean_inc_n(v_a_1572_, 2);
v___x_1686_ = l_Lean_mkAppB(v___x_1578_, v_a_1572_, v___y_1684_);
v___x_1687_ = lean_array_push(v___x_1674_, v_a_1572_);
v___x_1688_ = lean_array_push(v___x_1687_, v___y_1684_);
if (v_hasInst_1491_ == 0)
{
lean_dec(v___y_1684_);
v_proof_1620_ = v___x_1686_;
v_subst_1621_ = v___x_1688_;
v_substOld_1622_ = v_substOld_1676_;
goto v___jp_1619_;
}
else
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
lean_inc(v_a_1572_);
v___x_1689_ = lean_array_push(v_substOld_1676_, v_a_1572_);
v___x_1690_ = lean_array_push(v___x_1689_, v___y_1684_);
v_proof_1620_ = v___x_1686_;
v_subst_1621_ = v___x_1688_;
v_substOld_1622_ = v___x_1690_;
goto v___jp_1619_;
}
}
else
{
uint8_t v_tag_1691_; 
lean_dec_ref(v_substOld_1676_);
lean_dec_ref(v___x_1674_);
lean_dec_ref(v___x_1579_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1577_);
lean_dec(v_fst_1533_);
v_tag_1691_ = 1;
struct lean_results_1 _res = {v___y_1684_, v_tag_1691_};
return _res;
}
}
else
{
lean_object* v_e_x27_1692_; lean_object* v_proof_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
v_e_x27_1692_ = lean_ctor_get(v___x_1683_, 0);
v_proof_1693_ = lean_ctor_get(v___x_1683_, 1);
lean_inc_ref(v_e_x27_1692_);
v___x_1694_ = lean_array_push(v___x_1674_, v_e_x27_1692_);
v___x_1695_ = lean_array_get_size(v___x_1694_);
v___x_1696_ = l_Nat_testBit(v_rhsVarMask_1493_, v___x_1695_);
if (v___x_1696_ == 0)
{
lean_inc_ref(v_proof_1693_);
lean_inc_ref(v_e_x27_1692_);
v___y_1633_ = v_e_x27_1692_;
v___y_1634_ = v_substOld_1676_;
v___y_1635_ = v___x_1694_;
v_h_1636_ = v_proof_1693_;
goto v___jp_1632_;
}
else
{
lean_object* v___y_1697_; uint8_t v___y_1698_; 
lean_inc_ref(v_proof_1693_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_proof_1693_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
if (v___y_1698_ == 0)
{
lean_inc_ref(v_e_x27_1692_);
v___y_1633_ = v_e_x27_1692_;
v___y_1634_ = v_substOld_1676_;
v___y_1635_ = v___x_1694_;
v_h_1636_ = v___y_1697_;
goto v___jp_1632_;
}
else
{
uint8_t v_tag_1699_; 
lean_dec_ref(v___x_1694_);
lean_dec_ref(v_substOld_1676_);
lean_dec_ref(v___x_1579_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1577_);
lean_dec(v_fst_1533_);
v_tag_1699_ = 1;
struct lean_results_1 _res = {v___y_1697_, v_tag_1699_};
return _res;
}
}
}
}
}
default: 
{
lean_object* v___x_1701_; lean_object* v___y_1702_; uint8_t v___y_1703_; 
lean_del_object(v___x_1543_);
lean_del_object(v___x_1539_);
lean_del_object(v___x_1535_);
lean_del_object(v___x_1531_);
lean_del_object(v___x_1527_);
lean_del_object(v___x_1518_);
v___x_1701_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__0(v___x_1701_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
v___y_1702_ = _res.v0;
v___y_1703_ = _res.v1;
}
if (v___y_1703_ == 0)
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
lean_dec(v___y_1702_);
v___x_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1704_, 0, v_fst_1541_);
lean_ctor_set(v___x_1704_, 1, v___x_1577_);
v___x_1705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1705_, 0, v_fst_1537_);
lean_ctor_set(v___x_1705_, 1, v___x_1704_);
v___x_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1706_, 0, v_fst_1533_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1579_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v___x_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1578_);
lean_ctor_set(v___x_1708_, 1, v___x_1707_);
v___x_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1548_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
v_a_1509_ = v___x_1709_;
goto v___jp_1508_;
}
else
{
uint8_t v_tag_1710_; 
lean_dec_ref(v___x_1579_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1577_);
lean_dec(v_fst_1541_);
lean_dec(v_fst_1537_);
lean_dec(v_fst_1533_);
v_tag_1710_ = 1;
struct lean_results_1 _res = {v___y_1702_, v_tag_1710_};
return _res;
}
}
}
v___jp_1580_:
{
lean_object* v___x_1581_; 
lean_inc(v_a_1572_);
v___x_1581_ = lean_array_push(v_fst_1537_, v_a_1572_);
if (v_hasInst_1491_ == 0)
{
lean_object* v___x_1583_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 1, v___x_1577_);
v___x_1583_ = v___x_1543_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v_fst_1541_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v___x_1577_);
v___x_1583_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1585_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v___x_1583_);
lean_ctor_set(v___x_1539_, 0, v___x_1581_);
v___x_1585_ = v___x_1539_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v___x_1583_);
v___x_1585_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1587_; 
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 1, v___x_1585_);
v___x_1587_ = v___x_1535_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v_fst_1533_);
lean_ctor_set(v_reuseFailAlloc_1597_, 1, v___x_1585_);
v___x_1587_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
lean_object* v___x_1589_; 
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 1, v___x_1587_);
lean_ctor_set(v___x_1531_, 0, v___x_1579_);
v___x_1589_ = v___x_1531_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v___x_1587_);
v___x_1589_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
lean_object* v___x_1591_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v___x_1589_);
lean_ctor_set(v___x_1527_, 0, v___x_1578_);
v___x_1591_ = v___x_1527_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v___x_1578_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v___x_1589_);
v___x_1591_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
lean_object* v___x_1593_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v___x_1591_);
lean_ctor_set(v___x_1518_, 0, v___x_1548_);
v___x_1593_ = v___x_1518_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1548_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
v_a_1509_ = v___x_1593_;
goto v___jp_1508_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_inc(v_a_1572_);
v___x_1600_ = lean_array_push(v_fst_1541_, v_a_1572_);
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 1, v___x_1577_);
lean_ctor_set(v___x_1543_, 0, v___x_1600_);
v___x_1602_ = v___x_1543_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v___x_1577_);
v___x_1602_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1604_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v___x_1602_);
lean_ctor_set(v___x_1539_, 0, v___x_1581_);
v___x_1604_ = v___x_1539_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1606_; 
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 1, v___x_1604_);
v___x_1606_ = v___x_1535_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_fst_1533_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v___x_1604_);
v___x_1606_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
lean_object* v___x_1608_; 
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 1, v___x_1606_);
lean_ctor_set(v___x_1531_, 0, v___x_1579_);
v___x_1608_ = v___x_1531_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v___x_1606_);
v___x_1608_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
lean_object* v___x_1610_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v___x_1608_);
lean_ctor_set(v___x_1527_, 0, v___x_1578_);
v___x_1610_ = v___x_1527_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1578_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v___x_1608_);
v___x_1610_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
lean_object* v___x_1612_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v___x_1610_);
lean_ctor_set(v___x_1518_, 0, v___x_1548_);
v___x_1612_ = v___x_1518_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v___x_1548_);
lean_ctor_set(v_reuseFailAlloc_1613_, 1, v___x_1610_);
v___x_1612_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
v_a_1509_ = v___x_1612_;
goto v___jp_1508_;
}
}
}
}
}
}
}
}
v___jp_1619_:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1623_ = l_Lean_Expr_bindingBody_x21(v___x_1579_);
lean_dec_ref(v___x_1579_);
v___x_1624_ = l_Lean_Expr_bindingBody_x21(v___x_1623_);
lean_dec_ref(v___x_1623_);
v___x_1625_ = lean_nat_add(v_fst_1533_, v___x_1574_);
lean_dec(v_fst_1533_);
v___x_1626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1626_, 0, v_substOld_1622_);
lean_ctor_set(v___x_1626_, 1, v___x_1577_);
v___x_1627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1627_, 0, v_subst_1621_);
lean_ctor_set(v___x_1627_, 1, v___x_1626_);
v___x_1628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1625_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
v___x_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1624_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
v___x_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1630_, 0, v_proof_1620_);
lean_ctor_set(v___x_1630_, 1, v___x_1629_);
v___x_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1548_);
lean_ctor_set(v___x_1631_, 1, v___x_1630_);
v_a_1509_ = v___x_1631_;
goto v___jp_1508_;
}
v___jp_1632_:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
lean_inc_ref_n(v_h_1636_, 2);
v___x_1637_ = l_Lean_mkAppB(v___x_1578_, v___y_1633_, v_h_1636_);
v___x_1638_ = lean_array_push(v___y_1635_, v_h_1636_);
if (v_hasInst_1491_ == 0)
{
lean_dec_ref(v_h_1636_);
v_proof_1620_ = v___x_1637_;
v_subst_1621_ = v___x_1638_;
v_substOld_1622_ = v___y_1634_;
goto v___jp_1619_;
}
else
{
lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_inc(v_a_1572_);
v___x_1639_ = lean_array_push(v___y_1634_, v_a_1572_);
v___x_1640_ = lean_array_push(v___x_1639_, v_h_1636_);
v_proof_1620_ = v___x_1637_;
v_subst_1621_ = v___x_1638_;
v_substOld_1622_ = v___x_1640_;
goto v___jp_1619_;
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
v___jp_1508_:
{
size_t v___x_1510_; size_t v___x_1511_; 
v___x_1510_ = ((size_t)1ULL);
v___x_1511_ = lean_usize_add(v_i_1496_, v___x_1510_);
v_i_1496_ = v___x_1511_;
v_b_1497_ = v_a_1509_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___boxed(lean_object** _args){
lean_object* v_hasInst_1728_ = _args[0];
lean_object* v_argResults_1729_ = _args[1];
lean_object* v_rhsVarMask_1730_ = _args[2];
lean_object* v_as_1731_ = _args[3];
lean_object* v_sz_1732_ = _args[4];
lean_object* v_i_1733_ = _args[5];
lean_object* v_b_1734_ = _args[6];
lean_object* v___y_1735_ = _args[7];
lean_object* v___y_1736_ = _args[8];
lean_object* v___y_1737_ = _args[9];
lean_object* v___y_1738_ = _args[10];
lean_object* v___y_1739_ = _args[11];
lean_object* v___y_1740_ = _args[12];
lean_object* v___y_1741_ = _args[13];
lean_object* v___y_1742_ = _args[14];
lean_object* v___y_1743_ = _args[15];
lean_object* v___y_1744_ = _args[16];
_start:
{
uint8_t v_hasInst_boxed_1745_; size_t v_sz_boxed_1746_; size_t v_i_boxed_1747_; lean_object* v_res_1748_; 
v_hasInst_boxed_1745_ = lean_unbox(v_hasInst_1728_);
v_sz_boxed_1746_ = lean_unbox_usize(v_sz_1732_);
lean_dec(v_sz_1732_);
v_i_boxed_1747_ = lean_unbox_usize(v_i_1733_);
lean_dec(v_i_1733_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1(v_hasInst_boxed_1745_, v_argResults_1729_, v_rhsVarMask_1730_, v_as_1731_, v_sz_boxed_1746_, v_i_boxed_1747_, v_b_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
v_res_1748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1748_, 0, _res.v0);
}
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1738_);
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v_as_1731_);
lean_dec(v_rhsVarMask_1730_);
lean_dec_ref(v_argResults_1729_);
return v_res_1748_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__2(lean_object* v_as_1749_, size_t v_i_1750_, size_t v_stop_1751_){
_start:
{
uint8_t v___x_1752_; 
v___x_1752_ = lean_usize_dec_eq(v_i_1750_, v_stop_1751_);
if (v___x_1752_ == 0)
{
uint8_t v___x_1753_; uint8_t v___y_1755_; lean_object* v___x_1759_; 
v___x_1753_ = 1;
v___x_1759_ = lean_array_uget_borrowed(v_as_1749_, v_i_1750_);
if (lean_obj_tag(v___x_1759_) == 0)
{
uint8_t v_contextDependent_1760_; 
v_contextDependent_1760_ = lean_ctor_get_uint8(v___x_1759_, 1);
v___y_1755_ = v_contextDependent_1760_;
goto v___jp_1754_;
}
else
{
uint8_t v_contextDependent_1761_; 
v_contextDependent_1761_ = lean_ctor_get_uint8(v___x_1759_, sizeof(void*)*2 + 1);
v___y_1755_ = v_contextDependent_1761_;
goto v___jp_1754_;
}
v___jp_1754_:
{
if (v___y_1755_ == 0)
{
size_t v___x_1756_; size_t v___x_1757_; 
v___x_1756_ = ((size_t)1ULL);
v___x_1757_ = lean_usize_add(v_i_1750_, v___x_1756_);
v_i_1750_ = v___x_1757_;
goto _start;
}
else
{
return v___x_1753_;
}
}
}
else
{
uint8_t v___x_1762_; 
v___x_1762_ = 0;
return v___x_1762_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__2___boxed(lean_object* v_as_1763_, lean_object* v_i_1764_, lean_object* v_stop_1765_){
_start:
{
size_t v_i_boxed_1766_; size_t v_stop_boxed_1767_; uint8_t v_res_1768_; lean_object* v_r_1769_; 
v_i_boxed_1766_ = lean_unbox_usize(v_i_1764_);
lean_dec(v_i_1764_);
v_stop_boxed_1767_ = lean_unbox_usize(v_stop_1765_);
lean_dec(v_stop_1765_);
v_res_1768_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__2(v_as_1763_, v_i_boxed_1766_, v_stop_boxed_1767_);
lean_dec_ref(v_as_1763_);
v_r_1769_ = lean_box(v_res_1768_);
return v_r_1769_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1770_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_1771_ = lean_unsigned_to_nat(34u);
v___x_1772_ = lean_unsigned_to_nat(435u);
v___x_1773_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1___closed__0));
v___x_1774_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_1775_ = l_mkPanicMessageWithDecl(v___x_1774_, v___x_1773_, v___x_1772_, v___x_1771_, v___x_1770_);
return v___x_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0(lean_object* v_argKinds_1781_, lean_object* v_type_1782_, lean_object* v_proof_1783_, lean_object* v_rhsVarMask_1784_, lean_object* v_e_1785_, lean_object* v_argResults_1786_, uint8_t v_hasInst_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_){
_start:
{
lean_object* v___y_1803_; lean_object* v___y_1804_; uint8_t v___y_1805_; lean_object* v_j_1809_; lean_object* v___y_1811_; size_t v___y_1812_; lean_object* v_rhs_1813_; lean_object* v_subst_1821_; lean_object* v___y_1823_; uint8_t v___x_1865_; 
v_j_1809_ = lean_unsigned_to_nat(0u);
v_subst_1821_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__1));
v___x_1865_ = l_Lean_Expr_isApp(v_e_1785_);
if (v___x_1865_ == 0)
{
v___y_1823_ = v_subst_1821_;
goto v___jp_1822_;
}
else
{
lean_object* v___x_1866_; lean_object* v___x_1867_; 
v___x_1866_ = l_Lean_Expr_getAppNumArgs(v_e_1785_);
v___x_1867_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1866_, v_e_1785_);
lean_dec(v___x_1866_);
v___y_1823_ = v___x_1867_;
goto v___jp_1822_;
}
v___jp_1798_:
{
lean_object* v___x_1799_; 
v___x_1799_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__0, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__0);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_1799_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
}
v___jp_1802_:
{
uint8_t v___x_1806_; lean_object* v___x_1807_; uint8_t v_tag_1808_; 
v___x_1806_ = 0;
v___x_1807_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1807_, 0, v___y_1803_);
lean_ctor_set(v___x_1807_, 1, v___y_1804_);
lean_ctor_set_uint8(v___x_1807_, sizeof(void*)*2, v___x_1806_);
lean_ctor_set_uint8(v___x_1807_, sizeof(void*)*2 + 1, v___y_1805_);
v_tag_1808_ = 0;
struct lean_results_1 _res = {v___x_1807_, v_tag_1808_};
return _res;
}
v___jp_1810_:
{
lean_object* v___y_1814_; uint8_t v___y_1815_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_rhs_1813_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
if (v___y_1815_ == 0)
{
lean_object* v___x_1816_; uint8_t v___x_1817_; 
v___x_1816_ = lean_array_get_size(v_argResults_1786_);
v___x_1817_ = lean_nat_dec_lt(v_j_1809_, v___x_1816_);
if (v___x_1817_ == 0)
{
v___y_1803_ = v___y_1814_;
v___y_1804_ = v___y_1811_;
v___y_1805_ = v___x_1817_;
goto v___jp_1802_;
}
else
{
if (v___x_1817_ == 0)
{
v___y_1803_ = v___y_1814_;
v___y_1804_ = v___y_1811_;
v___y_1805_ = v___x_1817_;
goto v___jp_1802_;
}
else
{
size_t v___x_1818_; uint8_t v___x_1819_; 
v___x_1818_ = lean_usize_of_nat(v___x_1816_);
v___x_1819_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__2(v_argResults_1786_, v___y_1812_, v___x_1818_);
v___y_1803_ = v___y_1814_;
v___y_1804_ = v___y_1811_;
v___y_1805_ = v___x_1819_;
goto v___jp_1802_;
}
}
}
else
{
uint8_t v_tag_1820_; 
lean_dec(v___y_1811_);
v_tag_1820_ = 1;
struct lean_results_1 _res = {v___y_1814_, v_tag_1820_};
return _res;
}
}
v___jp_1822_:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; size_t v_sz_1833_; size_t v___x_1834_; lean_object* v___y_1835_; uint8_t v___y_1836_; 
v___x_1824_ = lean_array_get_size(v_argKinds_1781_);
lean_inc_ref(v_argKinds_1781_);
v___x_1825_ = l_Array_toSubarray___redArg(v_argKinds_1781_, v_j_1809_, v___x_1824_);
v___x_1826_ = lean_box(0);
v___x_1827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1827_, 0, v_subst_1821_);
lean_ctor_set(v___x_1827_, 1, v___x_1825_);
v___x_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1828_, 0, v_subst_1821_);
lean_ctor_set(v___x_1828_, 1, v___x_1827_);
v___x_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1829_, 0, v_j_1809_);
lean_ctor_set(v___x_1829_, 1, v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v_type_1782_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
v___x_1831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1831_, 0, v_proof_1783_);
lean_ctor_set(v___x_1831_, 1, v___x_1830_);
v___x_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1826_);
lean_ctor_set(v___x_1832_, 1, v___x_1831_);
v_sz_1833_ = lean_array_size(v___y_1823_);
v___x_1834_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__1(v_hasInst_1787_, v_argResults_1786_, v_rhsVarMask_1784_, v___y_1823_, v_sz_1833_, v___x_1834_, v___x_1832_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
lean_dec_ref(v___y_1823_);
if (v___y_1836_ == 0)
{
lean_object* v_fst_1837_; 
v_fst_1837_ = lean_ctor_get(v___y_1835_, 0);
if (!lean_is_scalar(v_fst_1837_))
{
lean_object* v_val_1862_; uint8_t v_tag_1863_; 
lean_inc_ref(v_fst_1837_);
lean_dec(v___y_1835_);
lean_dec_ref(v_argKinds_1781_);
v_val_1862_ = lean_ctor_get(v_fst_1837_, 0);
lean_inc(v_val_1862_);
lean_dec_ref_known(v_fst_1837_, 1);
v_tag_1863_ = 0;
struct lean_results_1 _res = {v_val_1862_, v_tag_1863_};
return _res;
}
else
{
lean_object* v_snd_1838_; lean_object* v_snd_1839_; lean_object* v_fst_1840_; lean_object* v_fst_1841_; lean_object* v_snd_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v_snd_1838_ = lean_ctor_get(v___y_1835_, 1);
lean_inc(v_snd_1838_);
lean_dec(v___y_1835_);
v_snd_1839_ = lean_ctor_get(v_snd_1838_, 1);
lean_inc(v_snd_1839_);
v_fst_1840_ = lean_ctor_get(v_snd_1838_, 0);
lean_inc(v_fst_1840_);
lean_dec(v_snd_1838_);
v_fst_1841_ = lean_ctor_get(v_snd_1839_, 0);
lean_inc(v_fst_1841_);
v_snd_1842_ = lean_ctor_get(v_snd_1839_, 1);
lean_inc(v_snd_1842_);
lean_dec(v_snd_1839_);
v___x_1843_ = l_Lean_Expr_cleanupAnnotations(v_fst_1841_);
lean_dec(v_fst_1841_);
v___x_1844_ = l_Lean_Expr_isApp(v___x_1843_);
if (v___x_1844_ == 0)
{
lean_dec_ref(v___x_1843_);
lean_dec(v_snd_1842_);
lean_dec(v_fst_1840_);
lean_dec_ref(v_argKinds_1781_);
goto v___jp_1798_;
}
else
{
lean_object* v___x_1845_; uint8_t v___x_1846_; 
v___x_1845_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1843_);
v___x_1846_ = l_Lean_Expr_isApp(v___x_1845_);
if (v___x_1846_ == 0)
{
lean_dec_ref(v___x_1845_);
lean_dec_ref(v___x_1843_);
lean_dec(v_snd_1842_);
lean_dec(v_fst_1840_);
lean_dec_ref(v_argKinds_1781_);
goto v___jp_1798_;
}
else
{
lean_object* v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1845_);
lean_dec_ref(v___x_1845_);
v___x_1848_ = l_Lean_Expr_isApp(v___x_1847_);
if (v___x_1848_ == 0)
{
lean_dec_ref(v___x_1847_);
lean_dec_ref(v___x_1843_);
lean_dec(v_snd_1842_);
lean_dec(v_fst_1840_);
lean_dec_ref(v_argKinds_1781_);
goto v___jp_1798_;
}
else
{
lean_object* v___x_1849_; lean_object* v___x_1850_; uint8_t v___x_1851_; 
v___x_1849_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1847_);
lean_dec_ref(v___x_1847_);
v___x_1850_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___closed__3));
v___x_1851_ = l_Lean_Expr_isConstOf(v___x_1849_, v___x_1850_);
lean_dec_ref(v___x_1849_);
if (v___x_1851_ == 0)
{
lean_dec_ref(v___x_1843_);
lean_dec(v_snd_1842_);
lean_dec(v_fst_1840_);
lean_dec_ref(v_argKinds_1781_);
goto v___jp_1798_;
}
else
{
lean_object* v_snd_1852_; lean_object* v_fst_1853_; lean_object* v_arg_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; 
v_snd_1852_ = lean_ctor_get(v_snd_1842_, 1);
lean_inc(v_snd_1852_);
lean_dec(v_snd_1842_);
v_fst_1853_ = lean_ctor_get(v_snd_1852_, 0);
lean_inc(v_fst_1853_);
lean_dec(v_snd_1852_);
v_arg_1854_ = lean_ctor_get(v___x_1843_, 1);
lean_inc_ref(v_arg_1854_);
lean_dec_ref(v___x_1843_);
v___x_1855_ = lean_expr_instantiate_rev(v_arg_1854_, v_fst_1853_);
lean_dec(v_fst_1853_);
lean_dec_ref(v_arg_1854_);
v___x_1856_ = lean_nat_dec_lt(v_j_1809_, v___x_1824_);
if (v___x_1856_ == 0)
{
lean_dec_ref(v_argKinds_1781_);
v___y_1811_ = v_fst_1840_;
v___y_1812_ = v___x_1834_;
v_rhs_1813_ = v___x_1855_;
goto v___jp_1810_;
}
else
{
if (v___x_1856_ == 0)
{
lean_dec_ref(v_argKinds_1781_);
v___y_1811_ = v_fst_1840_;
v___y_1812_ = v___x_1834_;
v_rhs_1813_ = v___x_1855_;
goto v___jp_1810_;
}
else
{
size_t v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = lean_usize_of_nat(v___x_1824_);
v___x_1858_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_spec__3(v___x_1851_, v_argKinds_1781_, v___x_1834_, v___x_1857_);
lean_dec_ref(v_argKinds_1781_);
if (v___x_1858_ == 0)
{
v___y_1811_ = v_fst_1840_;
v___y_1812_ = v___x_1834_;
v_rhs_1813_ = v___x_1855_;
goto v___jp_1810_;
}
else
{
lean_object* v___y_1859_; uint8_t v___y_1860_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_removeUnnecessaryCasts(v___x_1855_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
v___y_1859_ = _res.v0;
v___y_1860_ = _res.v1;
}
if (v___y_1860_ == 0)
{
v___y_1811_ = v_fst_1840_;
v___y_1812_ = v___x_1834_;
v_rhs_1813_ = v___y_1859_;
goto v___jp_1810_;
}
else
{
uint8_t v_tag_1861_; 
lean_dec(v_fst_1840_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1859_, v_tag_1861_};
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
else
{
uint8_t v_tag_1864_; 
lean_dec_ref(v_argKinds_1781_);
v_tag_1864_ = 1;
struct lean_results_1 _res = {v___y_1835_, v_tag_1864_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___boxed(lean_object** _args){
lean_object* v_argKinds_1868_ = _args[0];
lean_object* v_type_1869_ = _args[1];
lean_object* v_proof_1870_ = _args[2];
lean_object* v_rhsVarMask_1871_ = _args[3];
lean_object* v_e_1872_ = _args[4];
lean_object* v_argResults_1873_ = _args[5];
lean_object* v_hasInst_1874_ = _args[6];
lean_object* v___y_1875_ = _args[7];
lean_object* v___y_1876_ = _args[8];
lean_object* v___y_1877_ = _args[9];
lean_object* v___y_1878_ = _args[10];
lean_object* v___y_1879_ = _args[11];
lean_object* v___y_1880_ = _args[12];
lean_object* v___y_1881_ = _args[13];
lean_object* v___y_1882_ = _args[14];
lean_object* v___y_1883_ = _args[15];
lean_object* v___y_1884_ = _args[16];
_start:
{
uint8_t v_hasInst_boxed_1885_; lean_object* v_res_1886_; 
v_hasInst_boxed_1885_ = lean_unbox(v_hasInst_1874_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0(v_argKinds_1868_, v_type_1869_, v_proof_1870_, v_rhsVarMask_1871_, v_e_1872_, v_argResults_1873_, v_hasInst_boxed_1885_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
v_res_1886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1886_, 0, _res.v0);
}
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1876_);
lean_dec(v___y_1875_);
lean_dec_ref(v_argResults_1873_);
lean_dec_ref(v_e_1872_);
lean_dec(v_rhsVarMask_1871_);
return v_res_1886_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__1(uint8_t v___x_1887_, lean_object* v_x_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_){
_start:
{
lean_object* v___x_1899_; uint8_t v_tag_1900_; 
v___x_1899_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1899_, 0, v___x_1887_);
lean_ctor_set_uint8(v___x_1899_, 1, v___x_1887_);
v_tag_1900_ = 0;
struct lean_results_1 _res = {v___x_1899_, v_tag_1900_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__1___boxed(lean_object* v___x_1901_, lean_object* v_x_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
uint8_t v___x_16005__boxed_1913_; lean_object* v_res_1914_; 
v___x_16005__boxed_1913_ = lean_unbox(v___x_1901_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__1(v___x_16005__boxed_1913_, v_x_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
v_res_1914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1914_, 0, _res.v0);
}
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec_ref(v_x_1902_);
return v_res_1914_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2(lean_object* v___x_1917_, lean_object* v_argKinds_1918_, lean_object* v_mkNonRflResult_1919_, lean_object* v_x_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; uint8_t v___x_1935_; 
v___x_1931_ = lean_unsigned_to_nat(1u);
v___x_1932_ = lean_nat_sub(v___x_1917_, v___x_1931_);
v___x_1933_ = lean_unsigned_to_nat(0u);
v___x_1934_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___closed__0));
v___x_1935_ = 0;
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs(v_argKinds_1918_, v_mkNonRflResult_1919_, v_x_1920_, v___x_1932_, v___x_1933_, v___x_1934_, v___x_1935_, v___x_1935_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___boxed(lean_object* v___x_1938_, lean_object* v_argKinds_1939_, lean_object* v_mkNonRflResult_1940_, lean_object* v_x_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
lean_object* v_res_1952_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2(v___x_1938_, v_argKinds_1939_, v_mkNonRflResult_1940_, v_x_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v_res_1952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1952_, 0, _res.v0);
}
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec_ref(v___y_1947_);
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v_argKinds_1939_);
lean_dec(v___x_1938_);
return v_res_1952_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm(lean_object* v_e_1953_, lean_object* v_thm_1954_, lean_object* v_rhsVarMask_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_){
_start:
{
lean_object* v_type_1966_; lean_object* v_proof_1967_; lean_object* v_argKinds_1968_; lean_object* v_mkNonRflResult_1969_; lean_object* v_numArgs_1970_; lean_object* v___x_1971_; uint8_t v___x_1972_; 
v_type_1966_ = lean_ctor_get(v_thm_1954_, 0);
lean_inc_ref(v_type_1966_);
v_proof_1967_ = lean_ctor_get(v_thm_1954_, 1);
lean_inc_ref(v_proof_1967_);
v_argKinds_1968_ = lean_ctor_get(v_thm_1954_, 2);
lean_inc_ref_n(v_argKinds_1968_, 2);
lean_dec_ref(v_thm_1954_);
lean_inc_ref(v_e_1953_);
v_mkNonRflResult_1969_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__0___boxed), 17, 5);
lean_closure_set(v_mkNonRflResult_1969_, 0, v_argKinds_1968_);
lean_closure_set(v_mkNonRflResult_1969_, 1, v_type_1966_);
lean_closure_set(v_mkNonRflResult_1969_, 2, v_proof_1967_);
lean_closure_set(v_mkNonRflResult_1969_, 3, v_rhsVarMask_1955_);
lean_closure_set(v_mkNonRflResult_1969_, 4, v_e_1953_);
v_numArgs_1970_ = l_Lean_Expr_getAppNumArgs(v_e_1953_);
v___x_1971_ = lean_array_get_size(v_argKinds_1968_);
v___x_1972_ = lean_nat_dec_lt(v___x_1971_, v_numArgs_1970_);
if (v___x_1972_ == 0)
{
uint8_t v___x_1973_; 
v___x_1973_ = lean_nat_dec_lt(v_numArgs_1970_, v___x_1971_);
if (v___x_1973_ == 0)
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___y_1978_; uint8_t v___y_1979_; 
lean_dec(v_numArgs_1970_);
v___x_1974_ = lean_unsigned_to_nat(1u);
v___x_1975_ = lean_nat_sub(v___x_1971_, v___x_1974_);
v___x_1976_ = lean_unsigned_to_nat(0u);
v___x_1977_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm_simpEqArgs(v_argKinds_1968_, v_mkNonRflResult_1969_, v_e_1953_, v___x_1975_, v___x_1976_, v___x_1977_, v___x_1973_, v___x_1973_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
lean_dec_ref(v_argKinds_1968_);
struct lean_results_1 _res = {v___y_1978_, v___y_1979_};
return _res;
}
else
{
lean_object* v___x_1980_; lean_object* v___f_1981_; lean_object* v___y_1982_; uint8_t v___y_1983_; 
lean_dec_ref(v_mkNonRflResult_1969_);
lean_dec_ref(v_argKinds_1968_);
v___x_1980_ = lean_box(v___x_1972_);
v___f_1981_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__1___boxed), 12, 1);
lean_closure_set(v___f_1981_, 0, v___x_1980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v___f_1981_, v_e_1953_, v_numArgs_1970_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
lean_dec(v_numArgs_1970_);
struct lean_results_1 _res = {v___y_1982_, v___y_1983_};
return _res;
}
}
else
{
lean_object* v___f_1984_; lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; 
v___f_1984_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___lam__2___boxed), 14, 3);
lean_closure_set(v___f_1984_, 0, v___x_1971_);
lean_closure_set(v___f_1984_, 1, v_argKinds_1968_);
lean_closure_set(v___f_1984_, 2, v_mkNonRflResult_1969_);
v___x_1985_ = lean_nat_sub(v_numArgs_1970_, v___x_1971_);
lean_dec(v_numArgs_1970_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit(v___f_1984_, v_e_1953_, v___x_1985_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
lean_dec(v___x_1985_);
struct lean_results_1 _res = {v___y_1986_, v___y_1987_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm___boxed(lean_object* v_e_1988_, lean_object* v_thm_1989_, lean_object* v_rhsVarMask_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_){
_start:
{
lean_object* v_res_2001_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm(v_e_1988_, v_thm_1989_, v_rhsVarMask_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_, v_a_1999_);
v_res_2001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2001_, 0, _res.v0);
}
lean_dec(v_a_1999_);
lean_dec_ref(v_a_1998_);
lean_dec(v_a_1997_);
lean_dec_ref(v_a_1996_);
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
lean_dec(v_a_1993_);
lean_dec_ref(v_a_1992_);
lean_dec(v_a_1991_);
return v_res_2001_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgs(lean_object* v_e_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v_f_2013_; lean_object* v___y_2015_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; uint8_t v___x_2040_; 
v_f_2013_ = l_Lean_Expr_getAppFn(v_e_2002_);
v___x_2040_ = l_Lean_Expr_isMVar(v_f_2013_);
if (v___x_2040_ == 0)
{
v___y_2015_ = v_a_2003_;
v___y_2016_ = v_a_2004_;
v___y_2017_ = v_a_2005_;
v___y_2018_ = v_a_2006_;
v___y_2019_ = v_a_2007_;
v___y_2020_ = v_a_2008_;
v___y_2021_ = v_a_2009_;
v___y_2022_ = v_a_2010_;
v___y_2023_ = v_a_2011_;
goto v___jp_2014_;
}
else
{
lean_object* v___y_2041_; uint8_t v___y_2042_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(v_e_2002_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
v___y_2041_ = _res.v0;
v___y_2042_ = _res.v1;
}
if (v___y_2042_ == 0)
{
if (lean_obj_tag(v___y_2041_) == 1)
{
lean_object* v_val_2043_; lean_object* v___y_2044_; uint8_t v___y_2045_; 
lean_dec_ref(v_f_2013_);
lean_dec_ref(v_e_2002_);
v_val_2043_ = lean_ctor_get(v___y_2041_, 0);
lean_inc_n(v_val_2043_, 2);
lean_dec_ref_known(v___y_2041_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_val_2043_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
v___y_2044_ = _res.v0;
v___y_2045_ = _res.v1;
}
if (v___y_2045_ == 0)
{
uint8_t v___x_2046_; lean_object* v___x_2047_; uint8_t v_tag_2048_; 
v___x_2046_ = 0;
v___x_2047_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2047_, 0, v_val_2043_);
lean_ctor_set(v___x_2047_, 1, v___y_2044_);
lean_ctor_set_uint8(v___x_2047_, sizeof(void*)*2, v___x_2046_);
lean_ctor_set_uint8(v___x_2047_, sizeof(void*)*2 + 1, v___x_2046_);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v___x_2047_, v_tag_2048_};
return _res;
}
else
{
uint8_t v_tag_2049_; 
lean_dec(v_val_2043_);
v_tag_2049_ = 1;
struct lean_results_1 _res = {v___y_2044_, v_tag_2049_};
return _res;
}
}
else
{
lean_dec(v___y_2041_);
v___y_2015_ = v_a_2003_;
v___y_2016_ = v_a_2004_;
v___y_2017_ = v_a_2005_;
v___y_2018_ = v_a_2006_;
v___y_2019_ = v_a_2007_;
v___y_2020_ = v_a_2008_;
v___y_2021_ = v_a_2009_;
v___y_2022_ = v_a_2010_;
v___y_2023_ = v_a_2011_;
goto v___jp_2014_;
}
}
else
{
uint8_t v_tag_2050_; 
lean_dec_ref(v_f_2013_);
lean_dec_ref(v_e_2002_);
v_tag_2050_ = 1;
struct lean_results_1 _res = {v___y_2041_, v_tag_2050_};
return _res;
}
}
v___jp_2014_:
{
lean_object* v___y_2024_; uint8_t v___y_2025_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getCongrInfo___redArg(v_f_2013_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
v___y_2024_ = _res.v0;
v___y_2025_ = _res.v1;
}
if (v___y_2025_ == 0)
{
switch(lean_obj_tag(v___y_2024_))
{
case 0:
{
lean_object* v___x_2026_; uint8_t v_tag_2027_; 
lean_dec_ref(v_e_2002_);
v___x_2026_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v_tag_2027_ = 0;
struct lean_results_1 _res = {v___x_2026_, v_tag_2027_};
return _res;
}
case 1:
{
lean_object* v_prefixSize_2028_; lean_object* v_suffixSize_2029_; lean_object* v___y_2030_; uint8_t v___y_2031_; 
v_prefixSize_2028_ = lean_ctor_get(v___y_2024_, 0);
lean_inc(v_prefixSize_2028_);
v_suffixSize_2029_ = lean_ctor_get(v___y_2024_, 1);
lean_inc(v_suffixSize_2029_);
lean_dec_ref_known(v___y_2024_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpFixedPrefix(v_e_2002_, v_prefixSize_2028_, v_suffixSize_2029_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
v___y_2030_ = _res.v0;
v___y_2031_ = _res.v1;
}
lean_dec(v_prefixSize_2028_);
struct lean_results_1 _res = {v___y_2030_, v___y_2031_};
return _res;
}
case 2:
{
lean_object* v_rewritable_2032_; 
v_rewritable_2032_ = lean_ctor_get(v___y_2024_, 0);
lean_inc_ref(v_rewritable_2032_);
lean_dec_ref_known(v___y_2024_, 1);
return l_Lean_Meta_Sym_Simp_simpInterlaced(v_e_2002_, v_rewritable_2032_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
}
case 3:
{
lean_object* v_thm_2035_; lean_object* v_rhsVarMask_2036_; 
v_thm_2035_ = lean_ctor_get(v___y_2024_, 0);
lean_inc_ref(v_thm_2035_);
v_rhsVarMask_2036_ = lean_ctor_get(v___y_2024_, 1);
lean_inc(v_rhsVarMask_2036_);
lean_dec_ref_known(v___y_2024_, 2);
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpUsingCongrThm(v_e_2002_, v_thm_2035_, v_rhsVarMask_2036_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2039_; 
lean_dec_ref(v_e_2002_);
v_tag_2039_ = 1;
struct lean_results_1 _res = {v___y_2024_, v_tag_2039_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpAppArgs___boxed(lean_object* v_e_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v_res_2062_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpAppArgs(v_e_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_);
v_res_2062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2062_, 0, _res.v0);
}
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_a_2058_);
lean_dec_ref(v_a_2057_);
lean_dec(v_a_2056_);
lean_dec_ref(v_a_2055_);
lean_dec(v_a_2054_);
lean_dec_ref(v_a_2053_);
lean_dec(v_a_2052_);
return v_res_2062_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__1(void){
_start:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
v___x_2064_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_2065_ = lean_unsigned_to_nat(55u);
v___x_2066_ = lean_unsigned_to_nat(524u);
v___x_2067_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__0));
v___x_2068_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_2069_ = l_mkPanicMessageWithDecl(v___x_2068_, v___x_2067_, v___x_2066_, v___x_2065_, v___x_2064_);
return v___x_2069_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__2(void){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2070_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__2));
v___x_2071_ = lean_unsigned_to_nat(11u);
v___x_2072_ = lean_unsigned_to_nat(532u);
v___x_2073_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__0));
v___x_2074_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_2075_ = l_mkPanicMessageWithDecl(v___x_2074_, v___x_2073_, v___x_2072_, v___x_2071_, v___x_2070_);
return v___x_2075_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit(lean_object* v_stop_2076_, lean_object* v_e_2077_, lean_object* v_i_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_){
_start:
{
uint8_t v_cd_2090_; lean_object* v___x_2093_; uint8_t v___x_2094_; 
v___x_2093_ = lean_unsigned_to_nat(0u);
v___x_2094_ = lean_nat_dec_eq(v_i_2078_, v___x_2093_);
if (v___x_2094_ == 0)
{
if (lean_ptr_tag(v_e_2077_) == 5)
{
lean_object* v_fn_2095_; lean_object* v_arg_2096_; lean_object* v___x_2097_; lean_object* v_i_2098_; lean_object* v___y_2099_; uint8_t v___y_2100_; 
v_fn_2095_ = lean_ctor_get(v_e_2077_, 0);
lean_inc_ref_n(v_fn_2095_, 2);
v_arg_2096_ = lean_ctor_get(v_e_2077_, 1);
lean_inc_ref(v_arg_2096_);
v___x_2097_ = lean_unsigned_to_nat(1u);
v_i_2098_ = lean_nat_sub(v_i_2078_, v___x_2097_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit(v_stop_2076_, v_fn_2095_, v_i_2098_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2099_ = _res.v0;
v___y_2100_ = _res.v1;
}
if (v___y_2100_ == 0)
{
uint8_t v___x_2101_; 
v___x_2101_ = lean_nat_dec_lt(v_i_2098_, v_stop_2076_);
lean_dec(v_i_2098_);
if (v___x_2101_ == 0)
{
if (lean_obj_tag(v___y_2099_) == 0)
{
uint8_t v_contextDependent_2102_; 
lean_dec_ref(v_arg_2096_);
lean_dec_ref_known(v_e_2077_, 2);
lean_dec_ref(v_fn_2095_);
v_contextDependent_2102_ = lean_ctor_get_uint8(v___y_2099_, 1);
lean_dec_ref_known(v___y_2099_, 0);
v_cd_2090_ = v_contextDependent_2102_;
goto v___jp_2089_;
}
else
{
lean_object* v_e_x27_2103_; lean_object* v_proof_2104_; uint8_t v_contextDependent_2105_; 
v_e_x27_2103_ = lean_ctor_get(v___y_2099_, 0);
lean_inc_ref(v_e_x27_2103_);
v_proof_2104_ = lean_ctor_get(v___y_2099_, 1);
lean_inc_ref(v_proof_2104_);
v_contextDependent_2105_ = lean_ctor_get_uint8(v___y_2099_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_2099_, 2);
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_2077_, v_fn_2095_, v_arg_2096_, v_e_x27_2103_, v_proof_2104_, v___x_2094_, v_contextDependent_2105_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
}
else
{
lean_object* v___y_2108_; uint8_t v___y_2109_; 
lean_inc_ref(v_fn_2095_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_fn_2095_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2108_ = _res.v0;
v___y_2109_ = _res.v1;
}
if (v___y_2109_ == 0)
{
lean_object* v___y_2110_; uint8_t v___y_2111_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___y_2108_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2110_ = _res.v0;
v___y_2111_ = _res.v1;
}
if (v___y_2111_ == 0)
{
if (lean_obj_tag(v___y_2110_) == 7)
{
lean_object* v_binderType_2112_; lean_object* v_body_2113_; uint8_t v___x_2114_; 
v_binderType_2112_ = lean_ctor_get(v___y_2110_, 1);
lean_inc_ref(v_binderType_2112_);
v_body_2113_ = lean_ctor_get(v___y_2110_, 2);
lean_inc_ref(v_body_2113_);
lean_dec_ref_known(v___y_2110_, 3);
v___x_2114_ = l_Lean_Expr_hasLooseBVars(v_body_2113_);
lean_dec_ref(v_body_2113_);
if (v___x_2114_ == 0)
{
lean_object* v___y_2115_; uint8_t v___y_2116_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_2112_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2115_ = _res.v0;
v___y_2116_ = _res.v1;
}
if (v___y_2116_ == 0)
{
uint8_t v___x_2117_; 
v___x_2117_ = lean_unbox(v___y_2115_);
lean_dec(v___y_2115_);
if (v___x_2117_ == 0)
{
lean_object* v___x_2118_; 
lean_inc_ref(v_arg_2096_);
v___x_2118_ = lean_sym_simp(v_arg_2096_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
if (lean_ptr_tag(v___x_2118_) == 0)
{
lean_object* v_a_2119_; 
v_a_2119_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2119_);
lean_dec_ref_known(v___x_2118_, 1);
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_2077_, v_fn_2095_, v_arg_2096_, v___y_2099_, v_a_2119_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
else
{
lean_dec(v___y_2099_);
lean_dec_ref(v_arg_2096_);
lean_dec_ref(v_fn_2095_);
lean_dec_ref_known(v_e_2077_, 2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2118_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2118_);
lean_dec_ref(v___x_2118_);
return _res;
}
}
else
{
lean_object* v___x_2122_; 
v___x_2122_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2122_, 0, v___x_2094_);
lean_ctor_set_uint8(v___x_2122_, 1, v___x_2094_);
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_2077_, v_fn_2095_, v_arg_2096_, v___y_2099_, v___x_2122_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
}
else
{
uint8_t v_tag_2125_; 
lean_dec(v___y_2099_);
lean_dec_ref(v_arg_2096_);
lean_dec_ref(v_fn_2095_);
lean_dec_ref_known(v_e_2077_, 2);
v_tag_2125_ = 1;
struct lean_results_1 _res = {v___y_2115_, v_tag_2125_};
return _res;
}
}
else
{
lean_dec_ref(v_binderType_2112_);
if (lean_obj_tag(v___y_2099_) == 0)
{
uint8_t v_contextDependent_2126_; 
lean_dec_ref(v_arg_2096_);
lean_dec_ref_known(v_e_2077_, 2);
lean_dec_ref(v_fn_2095_);
v_contextDependent_2126_ = lean_ctor_get_uint8(v___y_2099_, 1);
lean_dec_ref_known(v___y_2099_, 0);
v_cd_2090_ = v_contextDependent_2126_;
goto v___jp_2089_;
}
else
{
lean_object* v_e_x27_2127_; lean_object* v_proof_2128_; uint8_t v_contextDependent_2129_; 
v_e_x27_2127_ = lean_ctor_get(v___y_2099_, 0);
lean_inc_ref(v_e_x27_2127_);
v_proof_2128_ = lean_ctor_get(v___y_2099_, 1);
lean_inc_ref(v_proof_2128_);
v_contextDependent_2129_ = lean_ctor_get_uint8(v___y_2099_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_2099_, 2);
return l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_mkCongrFun___redArg(v_e_2077_, v_fn_2095_, v_arg_2096_, v_e_x27_2127_, v_proof_2128_, v___x_2094_, v_contextDependent_2129_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
}
}
else
{
lean_object* v___x_2132_; 
lean_dec(v___y_2110_);
lean_dec(v___y_2099_);
lean_dec_ref(v_arg_2096_);
lean_dec_ref(v_fn_2095_);
lean_dec_ref_known(v_e_2077_, 2);
v___x_2132_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__1, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_2132_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
}
else
{
uint8_t v_tag_2135_; 
lean_dec(v___y_2099_);
lean_dec_ref(v_arg_2096_);
lean_dec_ref(v_fn_2095_);
lean_dec_ref_known(v_e_2077_, 2);
v_tag_2135_ = 1;
struct lean_results_1 _res = {v___y_2110_, v_tag_2135_};
return _res;
}
}
else
{
uint8_t v_tag_2136_; 
lean_dec(v___y_2099_);
lean_dec_ref(v_arg_2096_);
lean_dec_ref(v_fn_2095_);
lean_dec_ref_known(v_e_2077_, 2);
v_tag_2136_ = 1;
struct lean_results_1 _res = {v___y_2108_, v_tag_2136_};
return _res;
}
}
}
else
{
lean_dec(v_i_2098_);
lean_dec_ref(v_arg_2096_);
lean_dec_ref_known(v_e_2077_, 2);
lean_dec_ref(v_fn_2095_);
struct lean_results_1 _res = {v___y_2099_, v___y_2100_};
return _res;
}
}
else
{
lean_object* v___x_2137_; 
lean_dec_ref(v_e_2077_);
v___x_2137_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__2, &l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_2137_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
}
else
{
lean_object* v___x_2140_; uint8_t v_tag_2141_; 
lean_dec_ref(v_e_2077_);
v___x_2140_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v_tag_2141_ = 0;
struct lean_results_1 _res = {v___x_2140_, v_tag_2141_};
return _res;
}
v___jp_2089_:
{
lean_object* v___x_2091_; uint8_t v_tag_2092_; 
v___x_2091_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_cd_2090_);
v_tag_2092_ = 0;
struct lean_results_1 _res = {v___x_2091_, v_tag_2092_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit___boxed(lean_object* v_stop_2142_, lean_object* v_e_2143_, lean_object* v_i_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
lean_object* v_res_2155_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit(v_stop_2142_, v_e_2143_, v_i_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec(v_a_2153_);
lean_dec_ref(v_a_2152_);
lean_dec(v_a_2151_);
lean_dec_ref(v_a_2150_);
lean_dec(v_a_2149_);
lean_dec_ref(v_a_2148_);
lean_dec(v_a_2147_);
lean_dec_ref(v_a_2146_);
lean_dec(v_a_2145_);
lean_dec(v_i_2144_);
lean_dec(v_stop_2142_);
return v_res_2155_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__2(void){
_start:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2158_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__1));
v___x_2159_ = lean_unsigned_to_nat(2u);
v___x_2160_ = lean_unsigned_to_nat(507u);
v___x_2161_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__0));
v___x_2162_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit___closed__0));
v___x_2163_ = l_mkPanicMessageWithDecl(v___x_2162_, v___x_2161_, v___x_2160_, v___x_2159_, v___x_2158_);
return v___x_2163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpAppArgRange(lean_object* v_e_2164_, lean_object* v_start_2165_, lean_object* v_stop_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_){
_start:
{
uint8_t v___x_2177_; 
v___x_2177_ = lean_nat_dec_lt(v_start_2165_, v_stop_2166_);
if (v___x_2177_ == 0)
{
lean_object* v___x_2178_; 
lean_dec_ref(v_e_2164_);
v___x_2178_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__2, &l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__2_once, _init_l_Lean_Meta_Sym_Simp_simpAppArgRange___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpOverApplied_visit_spec__0(v___x_2178_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_);
}
else
{
lean_object* v_numArgs_2181_; uint8_t v___x_2182_; 
v_numArgs_2181_ = l_Lean_Expr_getAppNumArgs(v_e_2164_);
v___x_2182_ = lean_nat_dec_lt(v_numArgs_2181_, v_start_2165_);
if (v___x_2182_ == 0)
{
lean_object* v_numArgs_2183_; lean_object* v_stop_2184_; lean_object* v___y_2185_; uint8_t v___y_2186_; 
v_numArgs_2183_ = lean_nat_sub(v_numArgs_2181_, v_start_2165_);
lean_dec(v_numArgs_2181_);
v_stop_2184_ = lean_nat_sub(v_stop_2166_, v_start_2165_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpAppArgRange_visit(v_stop_2184_, v_e_2164_, v_numArgs_2183_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_);
v___y_2185_ = _res.v0;
v___y_2186_ = _res.v1;
}
lean_dec(v_numArgs_2183_);
lean_dec(v_stop_2184_);
struct lean_results_1 _res = {v___y_2185_, v___y_2186_};
return _res;
}
else
{
lean_object* v___x_2187_; uint8_t v_tag_2188_; 
lean_dec(v_numArgs_2181_);
lean_dec_ref(v_e_2164_);
v___x_2187_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_App_0__Lean_Meta_Sym_Simp_simpFixedPrefix_go___closed__8));
v_tag_2188_ = 0;
struct lean_results_1 _res = {v___x_2187_, v_tag_2188_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpAppArgRange___boxed(lean_object* v_e_2189_, lean_object* v_start_2190_, lean_object* v_stop_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_){
_start:
{
lean_object* v_res_2202_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpAppArgRange(v_e_2189_, v_start_2190_, v_stop_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
v_res_2202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2202_, 0, _res.v0);
}
lean_dec(v_a_2200_);
lean_dec_ref(v_a_2199_);
lean_dec(v_a_2198_);
lean_dec_ref(v_a_2197_);
lean_dec(v_a_2196_);
lean_dec_ref(v_a_2195_);
lean_dec(v_a_2194_);
lean_dec_ref(v_a_2193_);
lean_dec(v_a_2192_);
lean_dec(v_stop_2191_);
lean_dec(v_start_2190_);
return v_res_2202_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_App(builtin);
}
#ifdef __cplusplus
}
#endif
