// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Forall
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.Simp.Result import Lean.Meta.Sym.Util import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.AbstractS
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
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResultCD(uint8_t);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isTrueExpr___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_instantiateS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkForallFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_mkLambdaFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Expr_isArrow(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResult(uint8_t, uint8_t);
lean_object* l_Lean_Level_succ___override(lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sound"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ndrec"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "p'"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(153, 84, 71, 254, 8, 249, 37, 40)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__4;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__5_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "q"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 208, 133, 57, 225, 251, 103, 73)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__1;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(34, 153, 146, 175, 179, 220, 230, 134)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Arrow"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__1_value),LEAN_SCALAR_PTR_LITERAL(203, 51, 73, 212, 39, 172, 156, 118)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "arrow_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 43, 230, 22, 134, 52, 48, 206)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "arrow_congr_left"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 72, 118, 56, 86, 132, 84, 122)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "arrow_congr_right"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__4_value),LEAN_SCALAR_PTR_LITERAL(29, 119, 110, 93, 174, 252, 11, 102)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "arrow_true_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__6_value),LEAN_SCALAR_PTR_LITERAL(26, 244, 117, 192, 201, 44, 53, 165)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "arrow_true"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__8_value),LEAN_SCALAR_PTR_LITERAL(253, 60, 249, 93, 169, 23, 87, 100)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "true_arrow"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__10_value),LEAN_SCALAR_PTR_LITERAL(167, 3, 129, 158, 41, 225, 71, 211)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__12;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "true_arrow_congr_right"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__13_value),LEAN_SCALAR_PTR_LITERAL(118, 96, 91, 171, 163, 176, 69, 89)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__15;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "true_arrow_congr_left"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__16_value),LEAN_SCALAR_PTR_LITERAL(6, 117, 111, 18, 228, 157, 82, 38)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__17_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__18;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "true_arrow_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__19_value),LEAN_SCALAR_PTR_LITERAL(229, 237, 254, 33, 163, 119, 59, 188)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__20 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__20_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__21;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "false_arrow"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__22 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__23_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__22_value),LEAN_SCALAR_PTR_LITERAL(67, 232, 237, 20, 202, 143, 10, 43)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__23 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__23_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__24;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "false_arrow_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__25_value),LEAN_SCALAR_PTR_LITERAL(249, 202, 81, 21, 94, 79, 156, 30)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__26_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__27;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpArrowTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpArrowTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "implies_congr_right"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 214, 41, 106, 32, 244, 82, 54)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrow___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateForallS!"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrow___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forall expected"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_simpArrow___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__5;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrow___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "implies_congr_left"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrow___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__6_value),LEAN_SCALAR_PTR_LITERAL(19, 33, 3, 245, 8, 162, 217, 112)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__7_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpArrow___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "implies_congr"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpArrow___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__8_value),LEAN_SCALAR_PTR_LITERAL(141, 71, 54, 187, 9, 73, 178, 153)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpArrow___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpArrow___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpArrow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpArrow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "substr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 253, 121, 186, 205, 175, 35, 173)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "forall_prop_congr_dom"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 60, 41, 113, 120, 179, 141, 84)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "forall_prop_domain_congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 216, 34, 74, 208, 79, 94, 130)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.Sym.Simp.Forall"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "_private.Lean.Meta.Sym.Simp.Forall.0.Lean.Meta.Sym.Simp.simpForall'.simpPropDomain"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Sym_Simp_simpForall_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpForall_x27___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpForall_x27___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpForall_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpForall_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpExistsPropDomain___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__1_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "exists_prop_congr_dom"};
static const lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 186, 167, 124, 20, 150, 71, 194)}};
static const lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpExistsPropDomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Simp_simpForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simpArrow___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_simpForall___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpForall___closed__0_value;
static const lean_closure_object l_Lean_Meta_Sym_Simp_simpForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simp___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_simpForall___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpForall___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0(lean_object* v___x_9_, lean_object* v_a_10_, lean_object* v___x_11_, lean_object* v___x_12_, lean_object* v_xs_13_, lean_object* v___x_14_, lean_object* v_a_15_, lean_object* v___x_16_, lean_object* v_a_17_, lean_object* v___x_18_, lean_object* v___x_19_, lean_object* v_prop_20_, uint8_t v___x_21_, uint8_t v___x_22_, uint8_t v___x_23_, lean_object* v___x_24_, lean_object* v_p_25_, lean_object* v_q_26_, lean_object* v_h_27_, lean_object* v___x_28_, lean_object* v___x_29_, lean_object* v___x_30_, lean_object* v___x_31_, lean_object* v___x_32_, lean_object* v___x_33_, lean_object* v_p_x27_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___y_57_; uint8_t v___y_58_; 
v___x_40_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__0));
lean_inc_ref(v___x_9_);
v___x_41_ = l_Lean_Name_mkStr2(v___x_9_, v___x_40_);
lean_inc(v___x_11_);
lean_inc(v_a_10_);
v___x_42_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_42_, 0, v_a_10_);
lean_ctor_set(v___x_42_, 1, v___x_11_);
v___x_43_ = l_Lean_mkConst(v___x_41_, v___x_42_);
v___x_44_ = 0;
v___x_45_ = l_Lean_Expr_bvar___override(v___x_12_);
lean_inc_ref(v___x_45_);
v___x_46_ = l_Lean_mkAppN(v___x_45_, v_xs_13_);
lean_inc_ref(v___x_46_);
lean_inc_ref_n(v_a_15_, 4);
lean_inc(v___x_14_);
v___x_47_ = l_Lean_mkLambda(v___x_14_, v___x_44_, v_a_15_, v___x_46_);
lean_inc(v___x_16_);
v___x_48_ = l_Lean_Expr_bvar___override(v___x_16_);
lean_inc_ref_n(v_a_17_, 2);
v___x_49_ = l_Lean_mkAppB(v_a_17_, v___x_48_, v___x_45_);
v___x_50_ = l_Lean_mkLambda(v___x_18_, v___x_44_, v___x_49_, v___x_46_);
v___x_51_ = l_Lean_mkLambda(v___x_19_, v___x_44_, v_a_15_, v___x_50_);
v___x_52_ = l_Lean_mkLambda(v___x_14_, v___x_44_, v_a_15_, v___x_51_);
lean_inc_ref(v_p_x27_34_);
lean_inc_ref(v_prop_20_);
v___x_53_ = l_Lean_mkApp6(v___x_43_, v_a_15_, v_a_17_, v_prop_20_, v___x_47_, v___x_52_, v_p_x27_34_);
v___x_54_ = lean_mk_empty_array_with_capacity(v___x_16_);
lean_dec(v___x_16_);
lean_inc_ref(v___x_54_);
v___x_55_ = lean_array_push(v___x_54_, v_p_x27_34_);
v___x_56_ = l_Array_append___redArg(v___x_55_, v_xs_13_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_56_, v___x_53_, v___x_21_, v___x_22_, v___x_21_, v___x_22_, v___x_23_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v___y_57_ = _res.v0;
v___y_58_ = _res.v1;
}
lean_dec_ref(v___x_56_);
if (v___y_58_ == 0)
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___y_72_; uint8_t v___y_73_; 
v___x_59_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__1));
lean_inc_ref(v___x_9_);
v___x_60_ = l_Lean_Name_mkStr2(v___x_9_, v___x_59_);
lean_inc_n(v___x_24_, 3);
v___x_61_ = l_Lean_mkConst(v___x_60_, v___x_24_);
lean_inc_ref(v_h_27_);
lean_inc_ref_n(v_q_26_, 2);
lean_inc_ref_n(v_p_25_, 2);
lean_inc_ref_n(v_a_17_, 2);
lean_inc_ref_n(v_a_15_, 4);
v___x_62_ = l_Lean_mkApp5(v___x_61_, v_a_15_, v_a_17_, v_p_25_, v_q_26_, v_h_27_);
v___x_63_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__2));
v___x_64_ = l_Lean_Name_mkStr2(v___x_9_, v___x_63_);
v___x_65_ = l_Lean_mkConst(v___x_64_, v___x_24_);
lean_inc_ref(v___x_65_);
v___x_66_ = l_Lean_mkApp3(v___x_65_, v_a_15_, v_a_17_, v_p_25_);
v___x_67_ = l_Lean_mkApp3(v___x_65_, v_a_15_, v_a_17_, v_q_26_);
v___x_68_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__4));
v___x_69_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_69_, 0, v_a_10_);
lean_ctor_set(v___x_69_, 1, v___x_24_);
v___x_70_ = l_Lean_mkConst(v___x_68_, v___x_69_);
v___x_71_ = l_Lean_mkApp6(v___x_70_, v___x_28_, v_a_15_, v___x_66_, v___x_67_, v___y_57_, v___x_62_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_13_, v___x_29_, v___x_21_, v___x_22_, v___x_22_, v___x_23_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v___y_72_ = _res.v0;
v___y_73_ = _res.v1;
}
if (v___y_73_ == 0)
{
lean_object* v___y_74_; uint8_t v___y_75_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_13_, v___x_30_, v___x_21_, v___x_22_, v___x_22_, v___x_23_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v___y_74_ = _res.v0;
v___y_75_ = _res.v1;
}
if (v___y_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___y_78_; uint8_t v___y_79_; 
lean_inc_ref(v_q_26_);
v___x_76_ = lean_array_push(v___x_54_, v_q_26_);
lean_inc(v___y_72_);
lean_inc_ref(v_prop_20_);
v___x_77_ = l_Lean_mkApp3(v___x_31_, v_prop_20_, v___y_72_, v___y_74_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_76_, v___x_77_, v___x_21_, v___x_22_, v___x_21_, v___x_22_, v___x_23_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
lean_dec_ref(v___x_76_);
if (v___y_79_ == 0)
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___y_94_; uint8_t v___y_95_; 
v___x_80_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__5));
lean_inc_ref(v___x_32_);
v___x_81_ = l_Lean_Name_mkStr2(v___x_32_, v___x_80_);
v___x_82_ = l_Lean_mkConst(v___x_81_, v___x_11_);
v___x_83_ = l_Lean_mkAppB(v___x_82_, v_prop_20_, v___y_72_);
v___x_84_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___closed__6));
v___x_85_ = l_Lean_Name_mkStr2(v___x_32_, v___x_84_);
v___x_86_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_33_);
lean_ctor_set(v___x_86_, 1, v___x_24_);
v___x_87_ = l_Lean_mkConst(v___x_85_, v___x_86_);
lean_inc_ref(v_q_26_);
lean_inc_ref(v_p_25_);
v___x_88_ = l_Lean_mkApp6(v___x_87_, v_a_15_, v_p_25_, v___y_78_, v___x_83_, v_q_26_, v___x_71_);
v___x_89_ = lean_unsigned_to_nat(3u);
v___x_90_ = lean_mk_empty_array_with_capacity(v___x_89_);
v___x_91_ = lean_array_push(v___x_90_, v_p_25_);
v___x_92_ = lean_array_push(v___x_91_, v_q_26_);
v___x_93_ = lean_array_push(v___x_92_, v_h_27_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_93_, v___x_88_, v___x_21_, v___x_22_, v___x_21_, v___x_22_, v___x_23_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v___y_94_ = _res.v0;
v___y_95_ = _res.v1;
}
lean_dec_ref(v___x_93_);
struct lean_results_1 _res = {v___y_94_, v___y_95_};
return _res;
}
else
{
lean_dec(v___y_72_);
lean_dec_ref(v___x_71_);
lean_dec(v___x_33_);
lean_dec_ref(v___x_32_);
lean_dec_ref(v_h_27_);
lean_dec_ref(v_q_26_);
lean_dec_ref(v_p_25_);
lean_dec(v___x_24_);
lean_dec_ref(v_prop_20_);
lean_dec_ref(v_a_15_);
lean_dec(v___x_11_);
struct lean_results_1 _res = {v___y_78_, v___y_79_};
return _res;
}
}
else
{
lean_dec(v___y_72_);
lean_dec_ref(v___x_71_);
lean_dec_ref(v___x_54_);
lean_dec(v___x_33_);
lean_dec_ref(v___x_32_);
lean_dec_ref(v___x_31_);
lean_dec_ref(v_h_27_);
lean_dec_ref(v_q_26_);
lean_dec_ref(v_p_25_);
lean_dec(v___x_24_);
lean_dec_ref(v_prop_20_);
lean_dec_ref(v_a_15_);
lean_dec(v___x_11_);
struct lean_results_1 _res = {v___y_74_, v___y_75_};
return _res;
}
}
else
{
lean_dec_ref(v___x_71_);
lean_dec_ref(v___x_54_);
lean_dec(v___x_33_);
lean_dec_ref(v___x_32_);
lean_dec_ref(v___x_31_);
lean_dec_ref(v___x_30_);
lean_dec_ref(v_h_27_);
lean_dec_ref(v_q_26_);
lean_dec_ref(v_p_25_);
lean_dec(v___x_24_);
lean_dec_ref(v_prop_20_);
lean_dec_ref(v_a_15_);
lean_dec(v___x_11_);
struct lean_results_1 _res = {v___y_72_, v___y_73_};
return _res;
}
}
else
{
lean_dec_ref(v___x_54_);
lean_dec(v___x_33_);
lean_dec_ref(v___x_32_);
lean_dec_ref(v___x_31_);
lean_dec_ref(v___x_30_);
lean_dec_ref(v___x_29_);
lean_dec_ref(v___x_28_);
lean_dec_ref(v_h_27_);
lean_dec_ref(v_q_26_);
lean_dec_ref(v_p_25_);
lean_dec(v___x_24_);
lean_dec_ref(v_prop_20_);
lean_dec_ref(v_a_17_);
lean_dec_ref(v_a_15_);
lean_dec(v___x_11_);
lean_dec(v_a_10_);
lean_dec_ref(v___x_9_);
struct lean_results_1 _res = {v___y_57_, v___y_58_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___boxed(lean_object** _args){
lean_object* v___x_96_ = _args[0];
lean_object* v_a_97_ = _args[1];
lean_object* v___x_98_ = _args[2];
lean_object* v___x_99_ = _args[3];
lean_object* v_xs_100_ = _args[4];
lean_object* v___x_101_ = _args[5];
lean_object* v_a_102_ = _args[6];
lean_object* v___x_103_ = _args[7];
lean_object* v_a_104_ = _args[8];
lean_object* v___x_105_ = _args[9];
lean_object* v___x_106_ = _args[10];
lean_object* v_prop_107_ = _args[11];
lean_object* v___x_108_ = _args[12];
lean_object* v___x_109_ = _args[13];
lean_object* v___x_110_ = _args[14];
lean_object* v___x_111_ = _args[15];
lean_object* v_p_112_ = _args[16];
lean_object* v_q_113_ = _args[17];
lean_object* v_h_114_ = _args[18];
lean_object* v___x_115_ = _args[19];
lean_object* v___x_116_ = _args[20];
lean_object* v___x_117_ = _args[21];
lean_object* v___x_118_ = _args[22];
lean_object* v___x_119_ = _args[23];
lean_object* v___x_120_ = _args[24];
lean_object* v_p_x27_121_ = _args[25];
lean_object* v___y_122_ = _args[26];
lean_object* v___y_123_ = _args[27];
lean_object* v___y_124_ = _args[28];
lean_object* v___y_125_ = _args[29];
lean_object* v___y_126_ = _args[30];
_start:
{
uint8_t v___x_2331__boxed_127_; uint8_t v___x_2332__boxed_128_; uint8_t v___x_2333__boxed_129_; lean_object* v_res_130_; 
v___x_2331__boxed_127_ = lean_unbox(v___x_108_);
v___x_2332__boxed_128_ = lean_unbox(v___x_109_);
v___x_2333__boxed_129_ = lean_unbox(v___x_110_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0(v___x_96_, v_a_97_, v___x_98_, v___x_99_, v_xs_100_, v___x_101_, v_a_102_, v___x_103_, v_a_104_, v___x_105_, v___x_106_, v_prop_107_, v___x_2331__boxed_127_, v___x_2332__boxed_128_, v___x_2333__boxed_129_, v___x_111_, v_p_112_, v_q_113_, v_h_114_, v___x_115_, v___x_116_, v___x_117_, v___x_118_, v___x_119_, v___x_120_, v_p_x27_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec_ref(v_xs_100_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___lam__0(lean_object* v_k_131_, lean_object* v_b_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v___x_138_; 
lean_inc(v___y_136_);
lean_inc_ref(v___y_135_);
lean_inc(v___y_134_);
lean_inc_ref(v___y_133_);
v___x_138_ = lean_apply_6(v_k_131_, v_b_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_138_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_138_);
lean_dec_ref(v___x_138_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_139_, lean_object* v_b_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___lam__0(v_k_139_, v_b_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg(lean_object* v_name_147_, uint8_t v_bi_148_, lean_object* v_type_149_, lean_object* v_k_150_, uint8_t v_kind_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
lean_object* v___f_157_; lean_object* v___y_158_; uint8_t v___y_159_; 
v___f_157_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_157_, 0, v_k_150_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_147_, v_bi_148_, v_type_149_, v___f_157_, v_kind_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
v___y_158_ = _res.v0;
v___y_159_ = _res.v1;
}
if (v___y_159_ == 0)
{
uint8_t v_tag_160_; 
v_tag_160_ = 0;
struct lean_results_1 _res = {v___y_158_, v_tag_160_};
return _res;
}
else
{
uint8_t v_tag_161_; 
v_tag_161_ = 1;
struct lean_results_1 _res = {v___y_158_, v_tag_161_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg___boxed(lean_object* v_name_162_, lean_object* v_bi_163_, lean_object* v_type_164_, lean_object* v_k_165_, lean_object* v_kind_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
uint8_t v_bi_boxed_172_; uint8_t v_kind_boxed_173_; lean_object* v_res_174_; 
v_bi_boxed_172_ = lean_unbox(v_bi_163_);
v_kind_boxed_173_ = lean_unbox(v_kind_166_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg(v_name_162_, v_bi_boxed_172_, v_type_164_, v_k_165_, v_kind_boxed_173_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(lean_object* v_name_175_, lean_object* v_type_176_, lean_object* v_k_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
uint8_t v___x_183_; uint8_t v___x_184_; 
v___x_183_ = 0;
v___x_184_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg(v_name_175_, v___x_183_, v_type_176_, v_k_177_, v___x_184_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg___boxed(lean_object* v_name_187_, lean_object* v_type_188_, lean_object* v_k_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(v_name_187_, v_type_188_, v_k_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
return v_res_195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1(lean_object* v_xs_202_, lean_object* v___x_203_, uint8_t v___x_204_, uint8_t v___x_205_, uint8_t v___x_206_, lean_object* v_p_207_, lean_object* v_q_208_, lean_object* v_a_209_, lean_object* v___x_210_, lean_object* v_a_211_, lean_object* v___x_212_, lean_object* v___x_213_, lean_object* v___x_214_, lean_object* v___x_215_, lean_object* v___x_216_, lean_object* v___x_217_, lean_object* v_prop_218_, lean_object* v___x_219_, lean_object* v___x_220_, lean_object* v___x_221_, lean_object* v___x_222_, lean_object* v___x_223_, lean_object* v_h_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
lean_object* v___y_230_; uint8_t v___y_231_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_202_, v___x_203_, v___x_204_, v___x_205_, v___x_205_, v___x_206_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v___y_230_ = _res.v0;
v___y_231_ = _res.v1;
}
if (v___y_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___y_236_; uint8_t v___y_237_; 
v___x_232_ = lean_unsigned_to_nat(2u);
v___x_233_ = lean_mk_empty_array_with_capacity(v___x_232_);
lean_inc_ref(v_p_207_);
v___x_234_ = lean_array_push(v___x_233_, v_p_207_);
lean_inc_ref(v_q_208_);
v___x_235_ = lean_array_push(v___x_234_, v_q_208_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_235_, v___y_230_, v___x_204_, v___x_205_, v___x_204_, v___x_205_, v___x_206_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
lean_dec_ref(v___x_235_);
if (v___y_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___f_246_; lean_object* v___x_247_; 
v___x_238_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__0));
v___x_239_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__1));
lean_inc(v_a_209_);
v___x_240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_240_, 0, v_a_209_);
lean_ctor_set(v___x_240_, 1, v___x_210_);
lean_inc_ref(v___x_240_);
v___x_241_ = l_Lean_mkConst(v___x_239_, v___x_240_);
lean_inc(v___y_236_);
lean_inc_ref(v_a_211_);
v___x_242_ = l_Lean_mkAppB(v___x_241_, v_a_211_, v___y_236_);
v___x_243_ = lean_box(v___x_204_);
v___x_244_ = lean_box(v___x_205_);
v___x_245_ = lean_box(v___x_206_);
lean_inc_ref(v___x_242_);
v___f_246_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__0___boxed), 31, 25);
lean_closure_set(v___f_246_, 0, v___x_238_);
lean_closure_set(v___f_246_, 1, v_a_209_);
lean_closure_set(v___f_246_, 2, v___x_212_);
lean_closure_set(v___f_246_, 3, v___x_213_);
lean_closure_set(v___f_246_, 4, v_xs_202_);
lean_closure_set(v___f_246_, 5, v___x_214_);
lean_closure_set(v___f_246_, 6, v_a_211_);
lean_closure_set(v___f_246_, 7, v___x_215_);
lean_closure_set(v___f_246_, 8, v___y_236_);
lean_closure_set(v___f_246_, 9, v___x_216_);
lean_closure_set(v___f_246_, 10, v___x_217_);
lean_closure_set(v___f_246_, 11, v_prop_218_);
lean_closure_set(v___f_246_, 12, v___x_243_);
lean_closure_set(v___f_246_, 13, v___x_244_);
lean_closure_set(v___f_246_, 14, v___x_245_);
lean_closure_set(v___f_246_, 15, v___x_240_);
lean_closure_set(v___f_246_, 16, v_p_207_);
lean_closure_set(v___f_246_, 17, v_q_208_);
lean_closure_set(v___f_246_, 18, v_h_224_);
lean_closure_set(v___f_246_, 19, v___x_242_);
lean_closure_set(v___f_246_, 20, v___x_219_);
lean_closure_set(v___f_246_, 21, v___x_220_);
lean_closure_set(v___f_246_, 22, v___x_221_);
lean_closure_set(v___f_246_, 23, v___x_222_);
lean_closure_set(v___f_246_, 24, v___x_223_);
v___x_247_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___closed__3));
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(v___x_247_, v___x_242_, v___f_246_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
}
else
{
lean_dec_ref(v_h_224_);
lean_dec(v___x_223_);
lean_dec_ref(v___x_222_);
lean_dec_ref(v___x_221_);
lean_dec_ref(v___x_220_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v_prop_218_);
lean_dec(v___x_217_);
lean_dec(v___x_216_);
lean_dec(v___x_215_);
lean_dec(v___x_214_);
lean_dec(v___x_213_);
lean_dec(v___x_212_);
lean_dec_ref(v_a_211_);
lean_dec(v___x_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_q_208_);
lean_dec_ref(v_p_207_);
lean_dec_ref(v_xs_202_);
struct lean_results_1 _res = {v___y_236_, v___y_237_};
return _res;
}
}
else
{
lean_dec_ref(v_h_224_);
lean_dec(v___x_223_);
lean_dec_ref(v___x_222_);
lean_dec_ref(v___x_221_);
lean_dec_ref(v___x_220_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v_prop_218_);
lean_dec(v___x_217_);
lean_dec(v___x_216_);
lean_dec(v___x_215_);
lean_dec(v___x_214_);
lean_dec(v___x_213_);
lean_dec(v___x_212_);
lean_dec_ref(v_a_211_);
lean_dec(v___x_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_q_208_);
lean_dec_ref(v_p_207_);
lean_dec_ref(v_xs_202_);
struct lean_results_1 _res = {v___y_230_, v___y_231_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___boxed(lean_object** _args){
lean_object* v_xs_250_ = _args[0];
lean_object* v___x_251_ = _args[1];
lean_object* v___x_252_ = _args[2];
lean_object* v___x_253_ = _args[3];
lean_object* v___x_254_ = _args[4];
lean_object* v_p_255_ = _args[5];
lean_object* v_q_256_ = _args[6];
lean_object* v_a_257_ = _args[7];
lean_object* v___x_258_ = _args[8];
lean_object* v_a_259_ = _args[9];
lean_object* v___x_260_ = _args[10];
lean_object* v___x_261_ = _args[11];
lean_object* v___x_262_ = _args[12];
lean_object* v___x_263_ = _args[13];
lean_object* v___x_264_ = _args[14];
lean_object* v___x_265_ = _args[15];
lean_object* v_prop_266_ = _args[16];
lean_object* v___x_267_ = _args[17];
lean_object* v___x_268_ = _args[18];
lean_object* v___x_269_ = _args[19];
lean_object* v___x_270_ = _args[20];
lean_object* v___x_271_ = _args[21];
lean_object* v_h_272_ = _args[22];
lean_object* v___y_273_ = _args[23];
lean_object* v___y_274_ = _args[24];
lean_object* v___y_275_ = _args[25];
lean_object* v___y_276_ = _args[26];
lean_object* v___y_277_ = _args[27];
_start:
{
uint8_t v___x_2606__boxed_278_; uint8_t v___x_2607__boxed_279_; uint8_t v___x_2608__boxed_280_; lean_object* v_res_281_; 
v___x_2606__boxed_278_ = lean_unbox(v___x_252_);
v___x_2607__boxed_279_ = lean_unbox(v___x_253_);
v___x_2608__boxed_280_ = lean_unbox(v___x_254_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1(v_xs_250_, v___x_251_, v___x_2606__boxed_278_, v___x_2607__boxed_279_, v___x_2608__boxed_280_, v_p_255_, v_q_256_, v_a_257_, v___x_258_, v_a_259_, v___x_260_, v___x_261_, v___x_262_, v___x_263_, v___x_264_, v___x_265_, v_prop_266_, v___x_267_, v___x_268_, v___x_269_, v___x_270_, v___x_271_, v_h_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
return v_res_281_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__2(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = l_Lean_Level_ofNat(v___x_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_287_ = lean_box(0);
v___x_288_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__2, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__2_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__2);
v___x_289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_287_);
return v___x_289_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__4(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_290_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3);
v___x_291_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__1));
v___x_292_ = l_Lean_mkConst(v___x_291_, v___x_290_);
return v___x_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2(lean_object* v_p_296_, lean_object* v_xs_297_, lean_object* v_prop_298_, uint8_t v___x_299_, uint8_t v___x_300_, uint8_t v___x_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v___x_304_, lean_object* v___x_305_, lean_object* v___x_306_, lean_object* v___x_307_, lean_object* v_q_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___y_322_; uint8_t v___y_323_; 
v___x_314_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__0));
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = lean_box(0);
v___x_317_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3);
v___x_318_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__4, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__4_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__4);
lean_inc_ref(v_p_296_);
v___x_319_ = l_Lean_mkAppN(v_p_296_, v_xs_297_);
lean_inc_ref(v_q_308_);
v___x_320_ = l_Lean_mkAppN(v_q_308_, v_xs_297_);
lean_inc_ref(v___x_320_);
lean_inc_ref(v___x_319_);
lean_inc_ref(v_prop_298_);
v___x_321_ = l_Lean_mkApp3(v___x_318_, v_prop_298_, v___x_319_, v___x_320_);
lean_inc_ref(v___x_321_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_297_, v___x_321_, v___x_299_, v___x_300_, v___x_300_, v___x_301_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_322_ = _res.v0;
v___y_323_ = _res.v1;
}
if (v___y_323_ == 0)
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___f_328_; 
v___x_324_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__6));
v___x_325_ = lean_box(v___x_299_);
v___x_326_ = lean_box(v___x_300_);
v___x_327_ = lean_box(v___x_301_);
v___f_328_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__1___boxed), 28, 22);
lean_closure_set(v___f_328_, 0, v_xs_297_);
lean_closure_set(v___f_328_, 1, v___x_321_);
lean_closure_set(v___f_328_, 2, v___x_325_);
lean_closure_set(v___f_328_, 3, v___x_326_);
lean_closure_set(v___f_328_, 4, v___x_327_);
lean_closure_set(v___f_328_, 5, v_p_296_);
lean_closure_set(v___f_328_, 6, v_q_308_);
lean_closure_set(v___f_328_, 7, v_a_302_);
lean_closure_set(v___f_328_, 8, v___x_316_);
lean_closure_set(v___f_328_, 9, v_a_303_);
lean_closure_set(v___f_328_, 10, v___x_317_);
lean_closure_set(v___f_328_, 11, v___x_304_);
lean_closure_set(v___f_328_, 12, v___x_305_);
lean_closure_set(v___f_328_, 13, v___x_315_);
lean_closure_set(v___f_328_, 14, v___x_324_);
lean_closure_set(v___f_328_, 15, v___x_306_);
lean_closure_set(v___f_328_, 16, v_prop_298_);
lean_closure_set(v___f_328_, 17, v___x_319_);
lean_closure_set(v___f_328_, 18, v___x_320_);
lean_closure_set(v___f_328_, 19, v___x_318_);
lean_closure_set(v___f_328_, 20, v___x_314_);
lean_closure_set(v___f_328_, 21, v___x_307_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(v___x_324_, v___y_322_, v___f_328_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
}
else
{
lean_dec_ref(v___x_321_);
lean_dec_ref(v___x_320_);
lean_dec_ref(v___x_319_);
lean_dec_ref(v_q_308_);
lean_dec(v___x_307_);
lean_dec(v___x_306_);
lean_dec(v___x_305_);
lean_dec(v___x_304_);
lean_dec_ref(v_a_303_);
lean_dec(v_a_302_);
lean_dec_ref(v_prop_298_);
lean_dec_ref(v_xs_297_);
lean_dec_ref(v_p_296_);
struct lean_results_1 _res = {v___y_322_, v___y_323_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___boxed(lean_object** _args){
lean_object* v_p_331_ = _args[0];
lean_object* v_xs_332_ = _args[1];
lean_object* v_prop_333_ = _args[2];
lean_object* v___x_334_ = _args[3];
lean_object* v___x_335_ = _args[4];
lean_object* v___x_336_ = _args[5];
lean_object* v_a_337_ = _args[6];
lean_object* v_a_338_ = _args[7];
lean_object* v___x_339_ = _args[8];
lean_object* v___x_340_ = _args[9];
lean_object* v___x_341_ = _args[10];
lean_object* v___x_342_ = _args[11];
lean_object* v_q_343_ = _args[12];
lean_object* v___y_344_ = _args[13];
lean_object* v___y_345_ = _args[14];
lean_object* v___y_346_ = _args[15];
lean_object* v___y_347_ = _args[16];
lean_object* v___y_348_ = _args[17];
_start:
{
uint8_t v___x_2752__boxed_349_; uint8_t v___x_2753__boxed_350_; uint8_t v___x_2754__boxed_351_; lean_object* v_res_352_; 
v___x_2752__boxed_349_ = lean_unbox(v___x_334_);
v___x_2753__boxed_350_ = lean_unbox(v___x_335_);
v___x_2754__boxed_351_ = lean_unbox(v___x_336_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2(v_p_331_, v_xs_332_, v_prop_333_, v___x_2752__boxed_349_, v___x_2753__boxed_350_, v___x_2754__boxed_351_, v_a_337_, v_a_338_, v___x_339_, v___x_340_, v___x_341_, v___x_342_, v_q_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3(lean_object* v_xs_356_, lean_object* v_prop_357_, uint8_t v___x_358_, uint8_t v___x_359_, uint8_t v___x_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v___x_363_, lean_object* v___x_364_, lean_object* v___x_365_, lean_object* v_p_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___f_376_; 
v___x_372_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___closed__1));
v___x_373_ = lean_box(v___x_358_);
v___x_374_ = lean_box(v___x_359_);
v___x_375_ = lean_box(v___x_360_);
lean_inc_ref(v_a_362_);
v___f_376_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___boxed), 18, 12);
lean_closure_set(v___f_376_, 0, v_p_366_);
lean_closure_set(v___f_376_, 1, v_xs_356_);
lean_closure_set(v___f_376_, 2, v_prop_357_);
lean_closure_set(v___f_376_, 3, v___x_373_);
lean_closure_set(v___f_376_, 4, v___x_374_);
lean_closure_set(v___f_376_, 5, v___x_375_);
lean_closure_set(v___f_376_, 6, v_a_361_);
lean_closure_set(v___f_376_, 7, v_a_362_);
lean_closure_set(v___f_376_, 8, v___x_363_);
lean_closure_set(v___f_376_, 9, v___x_364_);
lean_closure_set(v___f_376_, 10, v___x_372_);
lean_closure_set(v___f_376_, 11, v___x_365_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(v___x_372_, v_a_362_, v___f_376_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___boxed(lean_object* v_xs_379_, lean_object* v_prop_380_, lean_object* v___x_381_, lean_object* v___x_382_, lean_object* v___x_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v___x_386_, lean_object* v___x_387_, lean_object* v___x_388_, lean_object* v_p_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
uint8_t v___x_2850__boxed_395_; uint8_t v___x_2851__boxed_396_; uint8_t v___x_2852__boxed_397_; lean_object* v_res_398_; 
v___x_2850__boxed_395_ = lean_unbox(v___x_381_);
v___x_2851__boxed_396_ = lean_unbox(v___x_382_);
v___x_2852__boxed_397_ = lean_unbox(v___x_383_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3(v_xs_379_, v_prop_380_, v___x_2850__boxed_395_, v___x_2851__boxed_396_, v___x_2852__boxed_397_, v_a_384_, v_a_385_, v___x_386_, v___x_387_, v___x_388_, v_p_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
return v_res_398_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_399_ = lean_unsigned_to_nat(0u);
v___x_400_ = l_Lean_Level_ofNat(v___x_399_);
return v___x_400_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__1(void){
_start:
{
lean_object* v___x_401_; lean_object* v_prop_402_; 
v___x_401_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0);
v_prop_402_ = l_Lean_mkSort(v___x_401_);
return v_prop_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkForallCongrFor(lean_object* v_xs_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v_prop_414_; uint8_t v___x_415_; uint8_t v___x_416_; uint8_t v___x_417_; lean_object* v___y_418_; uint8_t v___y_419_; 
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0);
v_prop_414_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__1, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__1_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__1);
v___x_415_ = 0;
v___x_416_ = 1;
v___x_417_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_406_, v_prop_414_, v___x_415_, v___x_416_, v___x_416_, v___x_417_, v_a_407_, v_a_408_, v_a_409_, v_a_410_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
lean_object* v___y_420_; uint8_t v___y_421_; 
lean_inc(v___y_418_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_418_, v_a_407_, v_a_408_, v_a_409_, v_a_410_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___f_426_; 
v___x_422_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__3));
v___x_423_ = lean_box(v___x_415_);
v___x_424_ = lean_box(v___x_416_);
v___x_425_ = lean_box(v___x_417_);
lean_inc(v___y_418_);
v___f_426_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__3___boxed), 16, 10);
lean_closure_set(v___f_426_, 0, v_xs_406_);
lean_closure_set(v___f_426_, 1, v_prop_414_);
lean_closure_set(v___f_426_, 2, v___x_423_);
lean_closure_set(v___f_426_, 3, v___x_424_);
lean_closure_set(v___f_426_, 4, v___x_425_);
lean_closure_set(v___f_426_, 5, v___y_420_);
lean_closure_set(v___f_426_, 6, v___y_418_);
lean_closure_set(v___f_426_, 7, v___x_412_);
lean_closure_set(v___f_426_, 8, v___x_422_);
lean_closure_set(v___f_426_, 9, v___x_413_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(v___x_422_, v___y_418_, v___f_426_, v_a_407_, v_a_408_, v_a_409_, v_a_410_);
}
else
{
uint8_t v_tag_429_; 
lean_dec(v___y_418_);
lean_dec_ref(v_xs_406_);
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_420_, v_tag_429_};
return _res;
}
}
else
{
lean_dec_ref(v_xs_406_);
struct lean_results_1 _res = {v___y_418_, v___y_419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkForallCongrFor___boxed(lean_object* v_xs_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor(v_xs_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0(lean_object* v_00_u03b1_437_, lean_object* v_name_438_, uint8_t v_bi_439_, lean_object* v_type_440_, lean_object* v_k_441_, uint8_t v_kind_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___redArg(v_name_438_, v_bi_439_, v_type_440_, v_k_441_, v_kind_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0___boxed(lean_object* v_00_u03b1_450_, lean_object* v_name_451_, lean_object* v_bi_452_, lean_object* v_type_453_, lean_object* v_k_454_, lean_object* v_kind_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
uint8_t v_bi_boxed_461_; uint8_t v_kind_boxed_462_; lean_object* v_res_463_; 
v_bi_boxed_461_ = lean_unbox(v_bi_452_);
v_kind_boxed_462_ = lean_unbox(v_kind_455_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0_spec__0(v_00_u03b1_450_, v_name_451_, v_bi_boxed_461_, v_type_453_, v_k_454_, v_kind_boxed_462_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
return v_res_463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0(lean_object* v_00_u03b1_464_, lean_object* v_name_465_, lean_object* v_type_466_, lean_object* v_k_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___redArg(v_name_465_, v_type_466_, v_k_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0___boxed(lean_object* v_00_u03b1_475_, lean_object* v_name_476_, lean_object* v_type_477_, lean_object* v_k_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_){
_start:
{
lean_object* v_res_484_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Sym_Simp_mkForallCongrFor_spec__0(v_00_u03b1_475_, v_name_476_, v_type_477_, v_k_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg(lean_object* v_declName_485_, lean_object* v_us_486_, lean_object* v___y_487_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Lean_Expr_const___override(v_declName_485_, v_us_486_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_489_, v___y_487_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg___boxed(lean_object* v_declName_492_, lean_object* v_us_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v_res_496_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg(v_declName_492_, v_us_493_, v___y_494_);
v_res_496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_496_, 0, _res.v0);
}
lean_dec(v___y_494_);
return v_res_496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0(lean_object* v_declName_497_, lean_object* v_us_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg(v_declName_497_, v_us_498_, v___y_500_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___boxed(lean_object* v_declName_508_, lean_object* v_us_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
lean_object* v_res_517_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0(v_declName_508_, v_us_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(lean_object* v_f_518_, lean_object* v_a_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_){
_start:
{
lean_object* v___y_528_; lean_object* v___x_532_; uint8_t v_debug_533_; 
v___x_532_ = lean_st_ref_get(v___y_521_);
v_debug_533_ = lean_ctor_get_uint8(v___x_532_, sizeof(void*)*13);
lean_dec(v___x_532_);
if (v_debug_533_ == 0)
{
v___y_528_ = v___y_521_;
goto v___jp_527_;
}
else
{
lean_object* v___y_534_; uint8_t v___y_535_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_518_, v___y_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
v___y_534_ = _res.v0;
v___y_535_ = _res.v1;
}
if (v___y_535_ == 0)
{
lean_object* v___y_536_; uint8_t v___y_537_; 
lean_dec(v___y_534_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
if (v___y_537_ == 0)
{
lean_dec(v___y_536_);
v___y_528_ = v___y_521_;
goto v___jp_527_;
}
else
{
uint8_t v_tag_538_; 
lean_dec_ref(v_a_519_);
lean_dec_ref(v_f_518_);
v_tag_538_ = 1;
struct lean_results_1 _res = {v___y_536_, v_tag_538_};
return _res;
}
}
else
{
uint8_t v_tag_539_; 
lean_dec_ref(v_a_519_);
lean_dec_ref(v_f_518_);
v_tag_539_ = 1;
struct lean_results_1 _res = {v___y_534_, v_tag_539_};
return _res;
}
}
v___jp_527_:
{
lean_object* v___x_529_; 
v___x_529_ = l_Lean_Expr_app___override(v_f_518_, v_a_519_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_529_, v___y_528_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1___boxed(lean_object* v_f_540_, lean_object* v_a_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_){
_start:
{
lean_object* v_res_549_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v_f_540_, v_a_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
v_res_549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_549_, 0, _res.v0);
}
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
return v_res_549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1(lean_object* v_f_550_, lean_object* v_a_u2081_551_, lean_object* v_a_u2082_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v___y_560_; uint8_t v___y_561_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v_f_550_, v_a_u2081_551_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_560_ = _res.v0;
v___y_561_ = _res.v1;
}
if (v___y_561_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v___y_560_, v_a_u2082_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
}
else
{
lean_dec_ref(v_a_u2082_552_);
struct lean_results_1 _res = {v___y_560_, v___y_561_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1___boxed(lean_object* v_f_564_, lean_object* v_a_u2081_565_, lean_object* v_a_u2082_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
lean_object* v_res_574_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1(v_f_564_, v_a_u2081_565_, v_a_u2082_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow(lean_object* v_e_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; 
if (lean_ptr_tag(v_e_580_) == 7)
{
lean_object* v_binderName_600_; lean_object* v_binderType_601_; lean_object* v_body_602_; uint8_t v_binderInfo_603_; uint8_t v___x_604_; 
v_binderName_600_ = lean_ctor_get(v_e_580_, 0);
v_binderType_601_ = lean_ctor_get(v_e_580_, 1);
v_body_602_ = lean_ctor_get(v_e_580_, 2);
v_binderInfo_603_ = lean_ctor_get_uint8(v_e_580_, sizeof(void*)*3 + 8);
v___x_604_ = l_Lean_Expr_hasLooseBVars(v_body_602_);
if (v___x_604_ == 0)
{
lean_object* v___y_605_; uint8_t v___y_606_; 
lean_inc_ref(v_body_602_);
lean_inc_ref(v_binderType_601_);
lean_inc(v_binderName_600_);
lean_dec_ref_known(v_e_580_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow(v_body_602_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v_arrow_607_; lean_object* v_infos_608_; lean_object* v_v_609_; lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_633_; 
v_arrow_607_ = lean_ctor_get(v___y_605_, 0);
v_infos_608_ = lean_ctor_get(v___y_605_, 1);
v_v_609_ = lean_ctor_get(v___y_605_, 2);
v_isSharedCheck_633_ = !lean_is_exclusive(v___y_605_);
if (v_isSharedCheck_633_ == 0)
{
v___x_611_ = v___y_605_;
v_isShared_612_ = v_isSharedCheck_633_;
goto v_resetjp_610_;
}
else
{
lean_inc(v_v_609_);
lean_inc(v_infos_608_);
lean_inc(v_arrow_607_);
lean_dec(v___y_605_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_633_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___y_613_; uint8_t v___y_614_; 
lean_inc_ref(v_binderType_601_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_601_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___y_619_; uint8_t v___y_620_; 
v___x_615_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2));
v___x_616_ = lean_box(0);
lean_inc(v_v_609_);
v___x_617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_617_, 0, v_v_609_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
lean_inc(v___y_613_);
v___x_618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_618_, 0, v___y_613_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg(v___x_615_, v___x_618_, v_a_582_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
if (v___y_620_ == 0)
{
lean_object* v___y_621_; uint8_t v___y_622_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1(v___y_619_, v_binderType_601_, v_arrow_607_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_627_; 
lean_inc(v_v_609_);
lean_inc(v___y_613_);
v___x_623_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_623_, 0, v_binderName_600_);
lean_ctor_set(v___x_623_, 1, v___y_613_);
lean_ctor_set(v___x_623_, 2, v_v_609_);
lean_ctor_set_uint8(v___x_623_, sizeof(void*)*3, v_binderInfo_603_);
v___x_624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
lean_ctor_set(v___x_624_, 1, v_infos_608_);
v___x_625_ = l_Lean_mkLevelIMax_x27(v___y_613_, v_v_609_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 2, v___x_625_);
lean_ctor_set(v___x_611_, 1, v___x_624_);
lean_ctor_set(v___x_611_, 0, v___y_621_);
v___x_627_ = v___x_611_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___y_621_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_629_, 2, v___x_625_);
v___x_627_ = v_reuseFailAlloc_629_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
uint8_t v_tag_628_; 
v_tag_628_ = 0;
struct lean_results_1 _res = {v___x_627_, v_tag_628_};
return _res;
}
}
else
{
uint8_t v_tag_630_; 
lean_dec(v___y_613_);
lean_del_object(v___x_611_);
lean_dec(v_v_609_);
lean_dec(v_infos_608_);
lean_dec(v_binderName_600_);
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_630_};
return _res;
}
}
else
{
uint8_t v_tag_631_; 
lean_dec(v___y_613_);
lean_del_object(v___x_611_);
lean_dec(v_v_609_);
lean_dec(v_infos_608_);
lean_dec_ref(v_arrow_607_);
lean_dec_ref(v_binderType_601_);
lean_dec(v_binderName_600_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_619_, v_tag_631_};
return _res;
}
}
else
{
uint8_t v_tag_632_; 
lean_del_object(v___x_611_);
lean_dec(v_v_609_);
lean_dec(v_infos_608_);
lean_dec_ref(v_arrow_607_);
lean_dec_ref(v_binderType_601_);
lean_dec(v_binderName_600_);
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_632_};
return _res;
}
}
}
else
{
lean_dec_ref(v_binderType_601_);
lean_dec(v_binderName_600_);
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
}
else
{
v___y_589_ = v_a_582_;
v___y_590_ = v_a_583_;
v___y_591_ = v_a_584_;
v___y_592_ = v_a_585_;
v___y_593_ = v_a_586_;
goto v___jp_588_;
}
}
else
{
v___y_589_ = v_a_582_;
v___y_590_ = v_a_583_;
v___y_591_ = v_a_584_;
v___y_592_ = v_a_585_;
v___y_593_ = v_a_586_;
goto v___jp_588_;
}
v___jp_588_:
{
lean_object* v___y_594_; uint8_t v___y_595_; 
lean_inc_ref(v_e_580_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_e_580_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v___y_594_ = _res.v0;
v___y_595_ = _res.v1;
}
if (v___y_595_ == 0)
{
lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v_tag_598_; 
v___x_596_ = lean_box(0);
v___x_597_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_597_, 0, v_e_580_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
lean_ctor_set(v___x_597_, 2, v___y_594_);
v_tag_598_ = 0;
struct lean_results_1 _res = {v___x_597_, v_tag_598_};
return _res;
}
else
{
uint8_t v_tag_599_; 
lean_dec_ref(v_e_580_);
v_tag_599_ = 1;
struct lean_results_1 _res = {v___y_594_, v_tag_599_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___boxed(lean_object* v_e_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow(v_e_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v_a_640_);
lean_dec_ref(v_a_639_);
lean_dec(v_a_638_);
lean_dec_ref(v_a_637_);
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
return v_res_642_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall_spec__0(lean_object* v_x_643_, uint8_t v_bi_644_, lean_object* v_t_645_, lean_object* v_b_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
lean_object* v___y_655_; lean_object* v___x_659_; uint8_t v_debug_660_; 
v___x_659_ = lean_st_ref_get(v___y_648_);
v_debug_660_ = lean_ctor_get_uint8(v___x_659_, sizeof(void*)*13);
lean_dec(v___x_659_);
if (v_debug_660_ == 0)
{
v___y_655_ = v___y_648_;
goto v___jp_654_;
}
else
{
lean_object* v___y_661_; uint8_t v___y_662_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_645_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_661_ = _res.v0;
v___y_662_ = _res.v1;
}
if (v___y_662_ == 0)
{
lean_object* v___y_663_; uint8_t v___y_664_; 
lean_dec(v___y_661_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
if (v___y_664_ == 0)
{
lean_dec(v___y_663_);
v___y_655_ = v___y_648_;
goto v___jp_654_;
}
else
{
uint8_t v_tag_665_; 
lean_dec_ref(v_b_646_);
lean_dec_ref(v_t_645_);
lean_dec(v_x_643_);
v_tag_665_ = 1;
struct lean_results_1 _res = {v___y_663_, v_tag_665_};
return _res;
}
}
else
{
uint8_t v_tag_666_; 
lean_dec_ref(v_b_646_);
lean_dec_ref(v_t_645_);
lean_dec(v_x_643_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_661_, v_tag_666_};
return _res;
}
}
v___jp_654_:
{
lean_object* v___x_656_; 
v___x_656_ = l_Lean_Expr_forallE___override(v_x_643_, v_t_645_, v_b_646_, v_bi_644_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_656_, v___y_655_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall_spec__0___boxed(lean_object* v_x_667_, lean_object* v_bi_668_, lean_object* v_t_669_, lean_object* v_b_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
uint8_t v_bi_boxed_678_; lean_object* v_res_679_; 
v_bi_boxed_678_ = lean_unbox(v_bi_668_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall_spec__0(v_x_667_, v_bi_boxed_678_, v_t_669_, v_b_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall(lean_object* v_e_680_, lean_object* v_infos_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
if (lean_obj_tag(v_infos_681_) == 1)
{
lean_object* v_head_689_; lean_object* v_tail_690_; lean_object* v_binderName_691_; uint8_t v_binderInfo_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_head_689_ = lean_ctor_get(v_infos_681_, 0);
lean_inc(v_head_689_);
v_tail_690_ = lean_ctor_get(v_infos_681_, 1);
lean_inc(v_tail_690_);
lean_dec_ref_known(v_infos_681_, 2);
v_binderName_691_ = lean_ctor_get(v_head_689_, 0);
lean_inc(v_binderName_691_);
v_binderInfo_692_ = lean_ctor_get_uint8(v_head_689_, sizeof(void*)*3);
lean_dec(v_head_689_);
v___x_693_ = l_Lean_Expr_cleanupAnnotations(v_e_680_);
v___x_694_ = l_Lean_Expr_isApp(v___x_693_);
if (v___x_694_ == 0)
{
uint8_t v_tag_695_; 
lean_dec_ref(v___x_693_);
lean_dec(v_binderName_691_);
lean_dec(v_tail_690_);
v_tag_695_ = 0;
struct lean_results_1 _res = {v_e_680_, v_tag_695_};
return _res;
}
else
{
lean_object* v___x_696_; uint8_t v___x_697_; 
v___x_696_ = l_Lean_Expr_appFnCleanup___redArg(v___x_693_);
v___x_697_ = l_Lean_Expr_isApp(v___x_696_);
if (v___x_697_ == 0)
{
uint8_t v_tag_698_; 
lean_dec_ref(v___x_696_);
lean_dec_ref(v___x_693_);
lean_dec(v_binderName_691_);
lean_dec(v_tail_690_);
v_tag_698_ = 0;
struct lean_results_1 _res = {v_e_680_, v_tag_698_};
return _res;
}
else
{
lean_object* v___x_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_699_ = l_Lean_Expr_appFnCleanup___redArg(v___x_696_);
v___x_700_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2));
v___x_701_ = l_Lean_Expr_isConstOf(v___x_699_, v___x_700_);
lean_dec_ref(v___x_699_);
if (v___x_701_ == 0)
{
uint8_t v_tag_702_; 
lean_dec_ref(v___x_696_);
lean_dec_ref(v___x_693_);
lean_dec(v_binderName_691_);
lean_dec(v_tail_690_);
v_tag_702_ = 0;
struct lean_results_1 _res = {v_e_680_, v_tag_702_};
return _res;
}
else
{
lean_object* v_arg_703_; lean_object* v_arg_704_; lean_object* v___y_705_; uint8_t v___y_706_; 
lean_dec_ref(v_e_680_);
v_arg_703_ = lean_ctor_get(v___x_693_, 1);
lean_inc_ref(v_arg_703_);
lean_dec_ref(v___x_693_);
v_arg_704_ = lean_ctor_get(v___x_696_, 1);
lean_inc_ref(v_arg_704_);
lean_dec_ref(v___x_696_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall(v_arg_703_, v_tail_690_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall_spec__0(v_binderName_691_, v_binderInfo_692_, v_arg_704_, v___y_705_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
}
else
{
lean_dec_ref(v_arg_704_);
lean_dec(v_binderName_691_);
struct lean_results_1 _res = {v___y_705_, v___y_706_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_709_; 
lean_dec(v_infos_681_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v_e_680_, v_tag_709_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall___boxed(lean_object* v_e_710_, lean_object* v_infos_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall(v_e_710_, v_infos_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_a_713_);
lean_dec_ref(v_a_712_);
return v_res_719_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(lean_object* v_head_720_, lean_object* v_00___721_){
_start:
{
lean_object* v_v_722_; uint8_t v___x_723_; 
v_v_722_ = lean_ctor_get(v_head_720_, 2);
v___x_723_ = l_Lean_Level_isZero(v_v_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0___boxed(lean_object* v_head_724_, lean_object* v_00___725_){
_start:
{
uint8_t v_res_726_; lean_object* v_r_727_; 
v_res_726_ = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(v_head_724_, v_00___725_);
lean_dec_ref(v_head_724_);
v_r_727_ = lean_box(v_res_726_);
return v_r_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg(lean_object* v_f_728_, lean_object* v_a_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
lean_object* v___y_738_; lean_object* v___x_742_; uint8_t v_debug_743_; 
v___x_742_ = lean_st_ref_get(v___y_731_);
v_debug_743_ = lean_ctor_get_uint8(v___x_742_, sizeof(void*)*13);
lean_dec(v___x_742_);
if (v_debug_743_ == 0)
{
v___y_738_ = v___y_731_;
goto v___jp_737_;
}
else
{
lean_object* v___y_744_; uint8_t v___y_745_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_728_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v___y_746_; uint8_t v___y_747_; 
lean_dec(v___y_744_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
if (v___y_747_ == 0)
{
lean_dec(v___y_746_);
v___y_738_ = v___y_731_;
goto v___jp_737_;
}
else
{
uint8_t v_tag_748_; 
lean_dec_ref(v_a_729_);
lean_dec_ref(v_f_728_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_746_, v_tag_748_};
return _res;
}
}
else
{
uint8_t v_tag_749_; 
lean_dec_ref(v_a_729_);
lean_dec_ref(v_f_728_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_749_};
return _res;
}
}
v___jp_737_:
{
lean_object* v___x_739_; 
v___x_739_ = l_Lean_Expr_app___override(v_f_728_, v_a_729_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_739_, v___y_738_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg___boxed(lean_object* v_f_750_, lean_object* v_a_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_){
_start:
{
lean_object* v_res_759_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg(v_f_750_, v_a_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
v_res_759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_759_, 0, _res.v0);
}
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
return v_res_759_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(lean_object* v_f_760_, lean_object* v_a_u2081_761_, lean_object* v_a_u2082_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v___y_773_; uint8_t v___y_774_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg(v_f_760_, v_a_u2081_761_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg(v___y_773_, v_a_u2082_762_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
}
else
{
lean_dec_ref(v_a_u2082_762_);
struct lean_results_1 _res = {v___y_773_, v___y_774_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0___boxed(lean_object* v_f_777_, lean_object* v_a_u2081_778_, lean_object* v_a_u2082_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
lean_object* v_res_790_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(v_f_777_, v_a_u2081_778_, v_a_u2082_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec(v___y_780_);
return v_res_790_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__12(void){
_start:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_815_ = lean_box(0);
v___x_816_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__11));
v___x_817_ = l_Lean_mkConst(v___x_816_, v___x_815_);
return v___x_817_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__15(void){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_822_ = lean_box(0);
v___x_823_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__14));
v___x_824_ = l_Lean_mkConst(v___x_823_, v___x_822_);
return v___x_824_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__18(void){
_start:
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_829_ = lean_box(0);
v___x_830_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__17));
v___x_831_ = l_Lean_mkConst(v___x_830_, v___x_829_);
return v___x_831_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__21(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = lean_box(0);
v___x_837_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__20));
v___x_838_ = l_Lean_mkConst(v___x_837_, v___x_836_);
return v___x_838_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__24(void){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_843_ = lean_box(0);
v___x_844_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__23));
v___x_845_ = l_Lean_mkConst(v___x_844_, v___x_843_);
return v___x_845_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__27(void){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_850_ = lean_box(0);
v___x_851_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__26));
v___x_852_ = l_Lean_mkConst(v___x_851_, v___x_850_);
return v___x_852_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows(lean_object* v_e_853_, lean_object* v_infos_854_, lean_object* v_simpBody_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___y_867_; uint8_t v___y_868_; lean_object* v___y_869_; lean_object* v___y_870_; uint8_t v___y_871_; uint8_t v___y_876_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; 
if (!lean_is_scalar(v_infos_854_))
{
lean_object* v_head_902_; lean_object* v_tail_903_; uint8_t v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; uint8_t v___y_909_; lean_object* v___x_914_; uint8_t v___x_915_; 
v_head_902_ = lean_ctor_get(v_infos_854_, 0);
v_tail_903_ = lean_ctor_get(v_infos_854_, 1);
v___x_914_ = l_Lean_Expr_cleanupAnnotations(v_e_853_);
v___x_915_ = l_Lean_Expr_isApp(v___x_914_);
if (v___x_915_ == 0)
{
lean_dec_ref(v___x_914_);
v___y_881_ = v_a_856_;
v___y_882_ = v_a_857_;
v___y_883_ = v_a_858_;
v___y_884_ = v_a_859_;
v___y_885_ = v_a_860_;
v___y_886_ = v_a_861_;
v___y_887_ = v_a_862_;
v___y_888_ = v_a_863_;
v___y_889_ = v_a_864_;
goto v___jp_880_;
}
else
{
lean_object* v___x_916_; uint8_t v___x_917_; 
v___x_916_ = l_Lean_Expr_appFnCleanup___redArg(v___x_914_);
v___x_917_ = l_Lean_Expr_isApp(v___x_916_);
if (v___x_917_ == 0)
{
lean_dec_ref(v___x_916_);
lean_dec_ref(v___x_914_);
v___y_881_ = v_a_856_;
v___y_882_ = v_a_857_;
v___y_883_ = v_a_858_;
v___y_884_ = v_a_859_;
v___y_885_ = v_a_860_;
v___y_886_ = v_a_861_;
v___y_887_ = v_a_862_;
v___y_888_ = v_a_863_;
v___y_889_ = v_a_864_;
goto v___jp_880_;
}
else
{
lean_object* v___x_918_; lean_object* v___x_919_; uint8_t v___x_920_; 
v___x_918_ = l_Lean_Expr_appFnCleanup___redArg(v___x_916_);
v___x_919_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow___closed__2));
v___x_920_ = l_Lean_Expr_isConstOf(v___x_918_, v___x_919_);
if (v___x_920_ == 0)
{
lean_dec_ref(v___x_918_);
lean_dec_ref(v___x_916_);
lean_dec_ref(v___x_914_);
v___y_881_ = v_a_856_;
v___y_882_ = v_a_857_;
v___y_883_ = v_a_858_;
v___y_884_ = v_a_859_;
v___y_885_ = v_a_860_;
v___y_886_ = v_a_861_;
v___y_887_ = v_a_862_;
v___y_888_ = v_a_863_;
v___y_889_ = v_a_864_;
goto v___jp_880_;
}
else
{
lean_object* v_arg_921_; lean_object* v_arg_922_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; uint8_t v___y_927_; lean_object* v___y_928_; lean_object* v___y_929_; uint8_t v___y_930_; uint8_t v___y_931_; lean_object* v___y_940_; uint8_t v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; uint8_t v___y_944_; uint8_t v___y_957_; lean_object* v___y_958_; lean_object* v___y_959_; lean_object* v___y_960_; uint8_t v___y_961_; lean_object* v_proof_974_; uint8_t v___y_975_; uint8_t v___y_976_; uint8_t v___y_990_; uint8_t v___y_991_; lean_object* v___y_1005_; uint8_t v___y_1006_; uint8_t v___y_1007_; uint8_t v___y_1013_; lean_object* v___y_1014_; uint8_t v___y_1015_; uint8_t v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; uint8_t v___y_1040_; lean_object* v___y_1054_; uint8_t v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; uint8_t v___y_1058_; lean_object* v___x_1071_; 
lean_dec_ref(v_e_853_);
v_arg_921_ = lean_ctor_get(v___x_914_, 1);
lean_inc_ref(v_arg_921_);
lean_dec_ref(v___x_914_);
v_arg_922_ = lean_ctor_get(v___x_916_, 1);
lean_inc_ref_n(v_arg_922_, 2);
lean_dec_ref(v___x_916_);
v___x_1071_ = lean_sym_simp(v_arg_922_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
if (lean_ptr_tag(v___x_1071_) == 0)
{
lean_object* v_a_1072_; lean_object* v___x_1073_; lean_object* v___y_1074_; uint8_t v___y_1075_; 
v_a_1072_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_a_1072_);
lean_dec_ref_known(v___x_1071_, 1);
v___x_1073_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_922_, v_a_1072_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v___x_1073_, v_a_859_);
v___y_1074_ = _res.v0;
v___y_1075_ = _res.v1;
}
lean_dec_ref(v___x_1073_);
if (v___y_1075_ == 0)
{
uint8_t v___y_1077_; uint8_t v___x_1126_; 
v___x_1126_ = lean_unbox(v___y_1074_);
if (v___x_1126_ == 0)
{
uint8_t v___x_1127_; 
v___x_1127_ = lean_unbox(v___y_1074_);
lean_dec(v___y_1074_);
v___y_1077_ = v___x_1127_;
goto v___jp_1076_;
}
else
{
lean_object* v___x_1128_; uint8_t v___x_1129_; 
lean_dec(v___y_1074_);
v___x_1128_ = lean_box(0);
v___x_1129_ = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(v_head_902_, v___x_1128_);
if (v___x_1129_ == 0)
{
v___y_1077_ = v___x_1129_;
goto v___jp_1076_;
}
else
{
lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1167_; 
lean_dec_ref(v___x_918_);
lean_dec_ref(v_simpBody_855_);
v_isSharedCheck_1167_ = !lean_is_exclusive(v_infos_854_);
if (v_isSharedCheck_1167_ == 0)
{
lean_object* v_unused_1168_; lean_object* v_unused_1169_; 
v_unused_1168_ = lean_ctor_get(v_infos_854_, 1);
lean_dec(v_unused_1168_);
v_unused_1169_ = lean_ctor_get(v_infos_854_, 0);
lean_dec(v_unused_1169_);
v___x_1131_ = v_infos_854_;
v_isShared_1132_ = v_isSharedCheck_1167_;
goto v_resetjp_1130_;
}
else
{
lean_dec(v_infos_854_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1167_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
if (lean_obj_tag(v_a_1072_) == 0)
{
uint8_t v_contextDependent_1133_; lean_object* v___y_1134_; uint8_t v___y_1135_; 
lean_dec_ref(v_arg_922_);
v_contextDependent_1133_ = lean_ctor_get_uint8(v_a_1072_, 1);
lean_dec_ref_known(v_a_1072_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_859_);
v___y_1134_ = _res.v0;
v___y_1135_ = _res.v1;
}
if (v___y_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1142_; 
v___x_1136_ = lean_box(0);
v___x_1137_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__24, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__24_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__24);
v___x_1138_ = l_Lean_Expr_app___override(v___x_1137_, v_arg_921_);
v___x_1139_ = 0;
v___x_1140_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1140_, 0, v___y_1134_);
lean_ctor_set(v___x_1140_, 1, v___x_1138_);
lean_ctor_set_uint8(v___x_1140_, sizeof(void*)*2, v___x_1139_);
lean_ctor_set_uint8(v___x_1140_, sizeof(void*)*2 + 1, v_contextDependent_1133_);
if (v_isShared_1132_ == 0)
{
lean_ctor_set_tag(v___x_1131_, 0);
lean_ctor_set(v___x_1131_, 1, v___x_1136_);
lean_ctor_set(v___x_1131_, 0, v___x_1140_);
v___x_1142_ = v___x_1131_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1140_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v___x_1136_);
v___x_1142_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
uint8_t v_tag_1143_; 
v_tag_1143_ = 0;
struct lean_results_1 _res = {v___x_1142_, v_tag_1143_};
return _res;
}
}
else
{
uint8_t v_tag_1145_; 
lean_del_object(v___x_1131_);
lean_dec_ref(v_arg_921_);
v_tag_1145_ = 1;
struct lean_results_1 _res = {v___y_1134_, v_tag_1145_};
return _res;
}
}
else
{
lean_object* v_proof_1146_; uint8_t v_contextDependent_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1165_; 
v_proof_1146_ = lean_ctor_get(v_a_1072_, 1);
v_contextDependent_1147_ = lean_ctor_get_uint8(v_a_1072_, sizeof(void*)*2 + 1);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_a_1072_);
if (v_isSharedCheck_1165_ == 0)
{
lean_object* v_unused_1166_; 
v_unused_1166_ = lean_ctor_get(v_a_1072_, 0);
lean_dec(v_unused_1166_);
v___x_1149_ = v_a_1072_;
v_isShared_1150_ = v_isSharedCheck_1165_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_proof_1146_);
lean_dec(v_a_1072_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1165_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___y_1151_; uint8_t v___y_1152_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_859_);
v___y_1151_ = _res.v0;
v___y_1152_ = _res.v1;
}
if (v___y_1152_ == 0)
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; lean_object* v___x_1158_; 
v___x_1153_ = lean_box(0);
v___x_1154_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__27, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__27_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__27);
v___x_1155_ = l_Lean_mkApp3(v___x_1154_, v_arg_922_, v_arg_921_, v_proof_1146_);
v___x_1156_ = 0;
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 1, v___x_1155_);
lean_ctor_set(v___x_1149_, 0, v___y_1151_);
v___x_1158_ = v___x_1149_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v___y_1151_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v___x_1155_);
lean_ctor_set_uint8(v_reuseFailAlloc_1163_, sizeof(void*)*2 + 1, v_contextDependent_1147_);
v___x_1158_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1160_; 
lean_ctor_set_uint8(v___x_1158_, sizeof(void*)*2, v___x_1156_);
if (v_isShared_1132_ == 0)
{
lean_ctor_set_tag(v___x_1131_, 0);
lean_ctor_set(v___x_1131_, 1, v___x_1153_);
lean_ctor_set(v___x_1131_, 0, v___x_1158_);
v___x_1160_ = v___x_1131_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1158_);
lean_ctor_set(v_reuseFailAlloc_1162_, 1, v___x_1153_);
v___x_1160_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
uint8_t v_tag_1161_; 
v_tag_1161_ = 0;
struct lean_results_1 _res = {v___x_1160_, v_tag_1161_};
return _res;
}
}
}
else
{
uint8_t v_tag_1164_; 
lean_del_object(v___x_1149_);
lean_dec_ref(v_proof_1146_);
lean_del_object(v___x_1131_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
v_tag_1164_ = 1;
struct lean_results_1 _res = {v___y_1151_, v_tag_1164_};
return _res;
}
}
}
}
}
}
v___jp_1076_:
{
lean_object* v___y_1078_; uint8_t v___y_1079_; 
lean_inc(v_tail_903_);
lean_inc_ref(v_arg_921_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows(v_arg_921_, v_tail_903_, v_simpBody_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
if (v___y_1079_ == 0)
{
lean_object* v_fst_1080_; lean_object* v_snd_1081_; lean_object* v___x_1082_; lean_object* v___y_1083_; uint8_t v___y_1084_; 
v_fst_1080_ = lean_ctor_get(v___y_1078_, 0);
lean_inc(v_fst_1080_);
v_snd_1081_ = lean_ctor_get(v___y_1078_, 1);
lean_inc(v_snd_1081_);
lean_dec(v___y_1078_);
v___x_1082_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_921_, v_fst_1080_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v___x_1082_, v_a_859_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
lean_dec_ref(v___x_1082_);
if (v___y_1084_ == 0)
{
uint8_t v___x_1085_; 
v___x_1085_ = lean_unbox(v___y_1083_);
if (v___x_1085_ == 0)
{
if (lean_obj_tag(v_a_1072_) == 0)
{
if (lean_obj_tag(v_fst_1080_) == 0)
{
uint8_t v_contextDependent_1086_; 
lean_dec_ref(v___x_918_);
v_contextDependent_1086_ = lean_ctor_get_uint8(v_a_1072_, 1);
lean_dec_ref_known(v_a_1072_, 0);
if (v_contextDependent_1086_ == 0)
{
uint8_t v_contextDependent_1087_; uint8_t v___x_1088_; 
v_contextDependent_1087_ = lean_ctor_get_uint8(v_fst_1080_, 1);
lean_dec_ref_known(v_fst_1080_, 0);
v___x_1088_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_1013_ = v___x_1088_;
v___y_1014_ = v_snd_1081_;
v___y_1015_ = v_contextDependent_1087_;
goto v___jp_1012_;
}
else
{
uint8_t v___x_1089_; 
lean_dec_ref_known(v_fst_1080_, 0);
v___x_1089_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_1013_ = v___x_1089_;
v___y_1014_ = v_snd_1081_;
v___y_1015_ = v___x_920_;
goto v___jp_1012_;
}
}
else
{
uint8_t v_contextDependent_1090_; 
lean_inc(v_head_902_);
lean_dec_ref_known(v_infos_854_, 2);
v_contextDependent_1090_ = lean_ctor_get_uint8(v_a_1072_, 1);
lean_dec_ref_known(v_a_1072_, 0);
if (v_contextDependent_1090_ == 0)
{
lean_object* v_e_x27_1091_; lean_object* v_proof_1092_; uint8_t v_contextDependent_1093_; uint8_t v___x_1094_; 
v_e_x27_1091_ = lean_ctor_get(v_fst_1080_, 0);
lean_inc_ref(v_e_x27_1091_);
v_proof_1092_ = lean_ctor_get(v_fst_1080_, 1);
lean_inc_ref(v_proof_1092_);
v_contextDependent_1093_ = lean_ctor_get_uint8(v_fst_1080_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_1080_, 2);
v___x_1094_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_1036_ = v___x_1094_;
v___y_1037_ = v_e_x27_1091_;
v___y_1038_ = v_proof_1092_;
v___y_1039_ = v_snd_1081_;
v___y_1040_ = v_contextDependent_1093_;
goto v___jp_1035_;
}
else
{
lean_object* v_e_x27_1095_; lean_object* v_proof_1096_; uint8_t v___x_1097_; 
v_e_x27_1095_ = lean_ctor_get(v_fst_1080_, 0);
lean_inc_ref(v_e_x27_1095_);
v_proof_1096_ = lean_ctor_get(v_fst_1080_, 1);
lean_inc_ref(v_proof_1096_);
lean_dec_ref_known(v_fst_1080_, 2);
v___x_1097_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_1036_ = v___x_1097_;
v___y_1037_ = v_e_x27_1095_;
v___y_1038_ = v_proof_1096_;
v___y_1039_ = v_snd_1081_;
v___y_1040_ = v___x_920_;
goto v___jp_1035_;
}
}
}
else
{
lean_inc(v_head_902_);
lean_dec_ref_known(v_infos_854_, 2);
if (lean_obj_tag(v_fst_1080_) == 0)
{
uint8_t v_contextDependent_1098_; 
v_contextDependent_1098_ = lean_ctor_get_uint8(v_a_1072_, sizeof(void*)*2 + 1);
if (v_contextDependent_1098_ == 0)
{
lean_object* v_e_x27_1099_; lean_object* v_proof_1100_; uint8_t v_contextDependent_1101_; uint8_t v___x_1102_; 
v_e_x27_1099_ = lean_ctor_get(v_a_1072_, 0);
lean_inc_ref(v_e_x27_1099_);
v_proof_1100_ = lean_ctor_get(v_a_1072_, 1);
lean_inc_ref(v_proof_1100_);
lean_dec_ref_known(v_a_1072_, 2);
v_contextDependent_1101_ = lean_ctor_get_uint8(v_fst_1080_, 1);
lean_dec_ref_known(v_fst_1080_, 0);
v___x_1102_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_1054_ = v_proof_1100_;
v___y_1055_ = v___x_1102_;
v___y_1056_ = v_e_x27_1099_;
v___y_1057_ = v_snd_1081_;
v___y_1058_ = v_contextDependent_1101_;
goto v___jp_1053_;
}
else
{
lean_object* v_e_x27_1103_; lean_object* v_proof_1104_; uint8_t v___x_1105_; 
lean_dec_ref_known(v_fst_1080_, 0);
v_e_x27_1103_ = lean_ctor_get(v_a_1072_, 0);
lean_inc_ref(v_e_x27_1103_);
v_proof_1104_ = lean_ctor_get(v_a_1072_, 1);
lean_inc_ref(v_proof_1104_);
lean_dec_ref_known(v_a_1072_, 2);
v___x_1105_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_1054_ = v_proof_1104_;
v___y_1055_ = v___x_1105_;
v___y_1056_ = v_e_x27_1103_;
v___y_1057_ = v_snd_1081_;
v___y_1058_ = v___x_920_;
goto v___jp_1053_;
}
}
else
{
lean_object* v_e_x27_1106_; lean_object* v_proof_1107_; uint8_t v_contextDependent_1108_; lean_object* v_e_x27_1109_; lean_object* v_proof_1110_; uint8_t v_contextDependent_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
v_e_x27_1106_ = lean_ctor_get(v_a_1072_, 0);
lean_inc_ref(v_e_x27_1106_);
v_proof_1107_ = lean_ctor_get(v_a_1072_, 1);
lean_inc_ref(v_proof_1107_);
v_contextDependent_1108_ = lean_ctor_get_uint8(v_a_1072_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1072_, 2);
v_e_x27_1109_ = lean_ctor_get(v_fst_1080_, 0);
lean_inc_ref(v_e_x27_1109_);
v_proof_1110_ = lean_ctor_get(v_fst_1080_, 1);
lean_inc_ref(v_proof_1110_);
v_contextDependent_1111_ = lean_ctor_get_uint8(v_fst_1080_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_1080_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_e_x27_1106_, v_a_859_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_unbox(v___y_1112_);
if (v___x_1114_ == 0)
{
uint8_t v___x_1115_; 
lean_dec(v___y_1083_);
v___x_1115_ = lean_unbox(v___y_1112_);
lean_dec(v___y_1112_);
v___y_924_ = v_e_x27_1109_;
v___y_925_ = v_proof_1107_;
v___y_926_ = v_proof_1110_;
v___y_927_ = v_contextDependent_1111_;
v___y_928_ = v_e_x27_1106_;
v___y_929_ = v_snd_1081_;
v___y_930_ = v_contextDependent_1108_;
v___y_931_ = v___x_1115_;
goto v___jp_923_;
}
else
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
lean_dec(v___y_1112_);
v___x_1116_ = lean_box(0);
v___x_1117_ = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(v_head_902_, v___x_1116_);
if (v___x_1117_ == 0)
{
lean_dec(v___y_1083_);
v___y_924_ = v_e_x27_1109_;
v___y_925_ = v_proof_1107_;
v___y_926_ = v_proof_1110_;
v___y_927_ = v_contextDependent_1111_;
v___y_928_ = v_e_x27_1106_;
v___y_929_ = v_snd_1081_;
v___y_930_ = v_contextDependent_1108_;
v___y_931_ = v___x_1117_;
goto v___jp_923_;
}
else
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
lean_dec_ref(v_e_x27_1106_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v___x_1118_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__21, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__21_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__21);
lean_inc_ref(v_e_x27_1109_);
v___x_1119_ = l_Lean_mkApp5(v___x_1118_, v_arg_922_, v_arg_921_, v_e_x27_1109_, v_proof_1107_, v_proof_1110_);
if (v_contextDependent_1108_ == 0)
{
uint8_t v___x_1120_; 
v___x_1120_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_867_ = v_e_x27_1109_;
v___y_868_ = v___x_1120_;
v___y_869_ = v___x_1119_;
v___y_870_ = v_snd_1081_;
v___y_871_ = v_contextDependent_1111_;
goto v___jp_866_;
}
else
{
uint8_t v___x_1121_; 
v___x_1121_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
v___y_867_ = v_e_x27_1109_;
v___y_868_ = v___x_1121_;
v___y_869_ = v___x_1119_;
v___y_870_ = v_snd_1081_;
v___y_871_ = v___x_920_;
goto v___jp_866_;
}
}
}
}
else
{
uint8_t v_tag_1122_; 
lean_dec_ref(v_proof_1110_);
lean_dec_ref(v_e_x27_1109_);
lean_dec_ref(v_proof_1107_);
lean_dec_ref(v_e_x27_1106_);
lean_dec(v___y_1083_);
lean_dec(v_snd_1081_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v_tag_1122_ = 1;
struct lean_results_1 _res = {v___y_1112_, v_tag_1122_};
return _res;
}
}
}
}
else
{
lean_inc(v_head_902_);
lean_dec(v___y_1083_);
lean_dec(v_snd_1081_);
lean_dec_ref(v___x_918_);
lean_dec_ref_known(v_infos_854_, 2);
if (lean_obj_tag(v_a_1072_) == 0)
{
uint8_t v_contextDependent_1123_; 
v_contextDependent_1123_ = lean_ctor_get_uint8(v_a_1072_, 1);
lean_dec_ref_known(v_a_1072_, 0);
v___y_1005_ = v_fst_1080_;
v___y_1006_ = v___y_1077_;
v___y_1007_ = v_contextDependent_1123_;
goto v___jp_1004_;
}
else
{
uint8_t v_contextDependent_1124_; 
v_contextDependent_1124_ = lean_ctor_get_uint8(v_a_1072_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1072_, 2);
v___y_1005_ = v_fst_1080_;
v___y_1006_ = v___y_1077_;
v___y_1007_ = v_contextDependent_1124_;
goto v___jp_1004_;
}
}
}
else
{
uint8_t v_tag_1125_; 
lean_dec(v_snd_1081_);
lean_dec(v_fst_1080_);
lean_dec(v_a_1072_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec_ref_known(v_infos_854_, 2);
v_tag_1125_ = 1;
struct lean_results_1 _res = {v___y_1083_, v_tag_1125_};
return _res;
}
}
else
{
lean_dec(v_a_1072_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec_ref_known(v_infos_854_, 2);
struct lean_results_1 _res = {v___y_1078_, v___y_1079_};
return _res;
}
}
}
else
{
uint8_t v_tag_1170_; 
lean_dec(v_a_1072_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec_ref_known(v_infos_854_, 2);
lean_dec_ref(v_simpBody_855_);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___y_1074_, v_tag_1170_};
return _res;
}
}
else
{
lean_object* v_a_1171_; uint8_t v_tag_1172_; 
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec_ref_known(v_infos_854_, 2);
lean_dec_ref(v_simpBody_855_);
v_a_1171_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_a_1171_);
lean_dec_ref_known(v___x_1071_, 1);
v_tag_1172_ = 1;
struct lean_results_1 _res = {v_a_1171_, v_tag_1172_};
return _res;
}
v___jp_923_:
{
lean_object* v___y_932_; uint8_t v___y_933_; 
lean_inc_ref(v___y_924_);
lean_inc_ref(v___y_928_);
lean_inc_ref(v___x_918_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(v___x_918_, v___y_928_, v___y_924_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_934_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__1));
v___x_935_ = l_Lean_Expr_constLevels_x21(v___x_918_);
lean_dec_ref(v___x_918_);
v___x_936_ = l_Lean_mkConst(v___x_934_, v___x_935_);
v___x_937_ = l_Lean_mkApp6(v___x_936_, v_arg_922_, v___y_928_, v_arg_921_, v___y_924_, v___y_925_, v___y_926_);
if (v___y_930_ == 0)
{
v___y_905_ = v___y_931_;
v___y_906_ = v___y_929_;
v___y_907_ = v___y_932_;
v___y_908_ = v___x_937_;
v___y_909_ = v___y_927_;
goto v___jp_904_;
}
else
{
v___y_905_ = v___y_931_;
v___y_906_ = v___y_929_;
v___y_907_ = v___y_932_;
v___y_908_ = v___x_937_;
v___y_909_ = v___x_920_;
goto v___jp_904_;
}
}
else
{
uint8_t v_tag_938_; 
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec_ref(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v_tag_938_ = 1;
struct lean_results_1 _res = {v___y_932_, v_tag_938_};
return _res;
}
}
v___jp_939_:
{
lean_object* v___y_945_; uint8_t v___y_946_; 
lean_inc_ref(v_arg_921_);
lean_inc_ref(v___y_942_);
lean_inc_ref(v___x_918_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(v___x_918_, v___y_942_, v_arg_921_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; uint8_t v_tag_954_; 
v___x_947_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__3));
v___x_948_ = l_Lean_Expr_constLevels_x21(v___x_918_);
lean_dec_ref(v___x_918_);
v___x_949_ = l_Lean_mkConst(v___x_947_, v___x_948_);
v___x_950_ = l_Lean_mkApp4(v___x_949_, v_arg_922_, v___y_942_, v_arg_921_, v___y_940_);
v___x_951_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_951_, 0, v___y_945_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
lean_ctor_set_uint8(v___x_951_, sizeof(void*)*2, v___y_944_);
lean_ctor_set_uint8(v___x_951_, sizeof(void*)*2 + 1, v___y_941_);
v___x_952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_952_, 0, v_head_902_);
lean_ctor_set(v___x_952_, 1, v___y_943_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v___x_951_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v_tag_954_ = 0;
struct lean_results_1 _res = {v___x_953_, v_tag_954_};
return _res;
}
else
{
uint8_t v_tag_955_; 
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec_ref(v___y_940_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v_tag_955_ = 1;
struct lean_results_1 _res = {v___y_945_, v_tag_955_};
return _res;
}
}
v___jp_956_:
{
lean_object* v___y_962_; uint8_t v___y_963_; 
lean_inc_ref(v___y_958_);
lean_inc_ref(v_arg_922_);
lean_inc_ref(v___x_918_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(v___x_918_, v_arg_922_, v___y_958_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v_tag_971_; 
v___x_964_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__5));
v___x_965_ = l_Lean_Expr_constLevels_x21(v___x_918_);
lean_dec_ref(v___x_918_);
v___x_966_ = l_Lean_mkConst(v___x_964_, v___x_965_);
v___x_967_ = l_Lean_mkApp4(v___x_966_, v_arg_922_, v_arg_921_, v___y_958_, v___y_959_);
v___x_968_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_968_, 0, v___y_962_);
lean_ctor_set(v___x_968_, 1, v___x_967_);
lean_ctor_set_uint8(v___x_968_, sizeof(void*)*2, v___y_961_);
lean_ctor_set_uint8(v___x_968_, sizeof(void*)*2 + 1, v___y_957_);
v___x_969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_969_, 0, v_head_902_);
lean_ctor_set(v___x_969_, 1, v___y_960_);
v___x_970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
v_tag_971_ = 0;
struct lean_results_1 _res = {v___x_970_, v_tag_971_};
return _res;
}
else
{
uint8_t v_tag_972_; 
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v_tag_972_ = 1;
struct lean_results_1 _res = {v___y_962_, v_tag_972_};
return _res;
}
}
v___jp_973_:
{
lean_object* v___y_977_; uint8_t v___y_978_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_859_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
lean_object* v_u_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v_tag_987_; 
v_u_979_ = lean_ctor_get(v_head_902_, 1);
lean_inc(v_u_979_);
lean_dec(v_head_902_);
v___x_980_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__7));
v___x_981_ = lean_box(0);
v___x_982_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_982_, 0, v_u_979_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = l_Lean_mkConst(v___x_980_, v___x_982_);
v___x_984_ = l_Lean_mkApp3(v___x_983_, v_arg_922_, v_arg_921_, v_proof_974_);
v___x_985_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_985_, 0, v___y_977_);
lean_ctor_set(v___x_985_, 1, v___x_984_);
lean_ctor_set_uint8(v___x_985_, sizeof(void*)*2, v___y_975_);
lean_ctor_set_uint8(v___x_985_, sizeof(void*)*2 + 1, v___y_976_);
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
lean_ctor_set(v___x_986_, 1, v___x_981_);
v_tag_987_ = 0;
struct lean_results_1 _res = {v___x_986_, v_tag_987_};
return _res;
}
else
{
uint8_t v_tag_988_; 
lean_dec_ref(v_proof_974_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec(v_head_902_);
v_tag_988_ = 1;
struct lean_results_1 _res = {v___y_977_, v_tag_988_};
return _res;
}
}
v___jp_989_:
{
lean_object* v___y_992_; uint8_t v___y_993_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_859_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
lean_object* v_u_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v_tag_1002_; 
v_u_994_ = lean_ctor_get(v_head_902_, 1);
lean_inc(v_u_994_);
lean_dec(v_head_902_);
v___x_995_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__9));
v___x_996_ = lean_box(0);
v___x_997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_997_, 0, v_u_994_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = l_Lean_mkConst(v___x_995_, v___x_997_);
v___x_999_ = l_Lean_Expr_app___override(v___x_998_, v_arg_922_);
v___x_1000_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1000_, 0, v___y_992_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
lean_ctor_set_uint8(v___x_1000_, sizeof(void*)*2, v___y_990_);
lean_ctor_set_uint8(v___x_1000_, sizeof(void*)*2 + 1, v___y_991_);
v___x_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v___x_996_);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
else
{
uint8_t v_tag_1003_; 
lean_dec_ref(v_arg_922_);
lean_dec(v_head_902_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1003_};
return _res;
}
}
v___jp_1004_:
{
if (v___y_1007_ == 0)
{
if (lean_ptr_tag(v___y_1005_) == 0)
{
uint8_t v_contextDependent_1008_; 
lean_dec_ref(v_arg_921_);
v_contextDependent_1008_ = lean_ctor_get_uint8(v___y_1005_, 1);
lean_dec_ref_known(v___y_1005_, 0);
v___y_990_ = v___y_1006_;
v___y_991_ = v_contextDependent_1008_;
goto v___jp_989_;
}
else
{
lean_object* v_proof_1009_; uint8_t v_contextDependent_1010_; 
v_proof_1009_ = lean_ctor_get(v___y_1005_, 1);
lean_inc_ref(v_proof_1009_);
v_contextDependent_1010_ = lean_ctor_get_uint8(v___y_1005_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_1005_, 2);
v_proof_974_ = v_proof_1009_;
v___y_975_ = v___y_1006_;
v___y_976_ = v_contextDependent_1010_;
goto v___jp_973_;
}
}
else
{
if (lean_ptr_tag(v___y_1005_) == 0)
{
lean_dec_ref_known(v___y_1005_, 0);
lean_dec_ref(v_arg_921_);
v___y_990_ = v___y_1006_;
v___y_991_ = v___x_920_;
goto v___jp_989_;
}
else
{
lean_object* v_proof_1011_; 
v_proof_1011_ = lean_ctor_get(v___y_1005_, 1);
lean_inc_ref(v_proof_1011_);
lean_dec_ref_known(v___y_1005_, 2);
v_proof_974_ = v_proof_1011_;
v___y_975_ = v___y_1006_;
v___y_976_ = v___x_920_;
goto v___jp_973_;
}
}
}
v___jp_1012_:
{
lean_object* v___y_1016_; uint8_t v___y_1017_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_922_, v_a_859_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
lean_dec_ref(v_arg_922_);
if (v___y_1017_ == 0)
{
uint8_t v___x_1018_; 
v___x_1018_ = lean_unbox(v___y_1016_);
lean_dec(v___y_1016_);
if (v___x_1018_ == 0)
{
lean_dec(v___y_1014_);
lean_dec_ref(v_arg_921_);
v___y_876_ = v___y_1015_;
goto v___jp_875_;
}
else
{
lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1019_ = lean_box(0);
v___x_1020_ = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(v_head_902_, v___x_1019_);
if (v___x_1020_ == 0)
{
lean_dec(v___y_1014_);
lean_dec_ref(v_arg_921_);
v___y_876_ = v___y_1015_;
goto v___jp_875_;
}
else
{
lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1031_; 
v_isSharedCheck_1031_ = !lean_is_exclusive(v_infos_854_);
if (v_isSharedCheck_1031_ == 0)
{
lean_object* v_unused_1032_; lean_object* v_unused_1033_; 
v_unused_1032_ = lean_ctor_get(v_infos_854_, 1);
lean_dec(v_unused_1032_);
v_unused_1033_ = lean_ctor_get(v_infos_854_, 0);
lean_dec(v_unused_1033_);
v___x_1022_ = v_infos_854_;
v_isShared_1023_ = v_isSharedCheck_1031_;
goto v_resetjp_1021_;
}
else
{
lean_dec(v_infos_854_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1031_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1028_; 
v___x_1024_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__12, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__12_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__12);
lean_inc_ref(v_arg_921_);
v___x_1025_ = l_Lean_Expr_app___override(v___x_1024_, v_arg_921_);
v___x_1026_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1026_, 0, v_arg_921_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
lean_ctor_set_uint8(v___x_1026_, sizeof(void*)*2, v___y_1013_);
lean_ctor_set_uint8(v___x_1026_, sizeof(void*)*2 + 1, v___y_1015_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set_tag(v___x_1022_, 0);
lean_ctor_set(v___x_1022_, 1, v___y_1014_);
lean_ctor_set(v___x_1022_, 0, v___x_1026_);
v___x_1028_ = v___x_1022_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v___x_1026_);
lean_ctor_set(v_reuseFailAlloc_1030_, 1, v___y_1014_);
v___x_1028_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
uint8_t v_tag_1029_; 
v_tag_1029_ = 0;
struct lean_results_1 _res = {v___x_1028_, v_tag_1029_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1034_; 
lean_dec(v___y_1014_);
lean_dec_ref(v_arg_921_);
lean_dec_ref_known(v_infos_854_, 2);
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1034_};
return _res;
}
}
v___jp_1035_:
{
lean_object* v___y_1041_; uint8_t v___y_1042_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v_arg_922_, v_a_859_);
v___y_1041_ = _res.v0;
v___y_1042_ = _res.v1;
}
if (v___y_1042_ == 0)
{
uint8_t v___x_1043_; 
v___x_1043_ = lean_unbox(v___y_1041_);
if (v___x_1043_ == 0)
{
uint8_t v___x_1044_; 
v___x_1044_ = lean_unbox(v___y_1041_);
lean_dec(v___y_1041_);
v___y_957_ = v___y_1040_;
v___y_958_ = v___y_1037_;
v___y_959_ = v___y_1038_;
v___y_960_ = v___y_1039_;
v___y_961_ = v___x_1044_;
goto v___jp_956_;
}
else
{
lean_object* v___x_1045_; uint8_t v___x_1046_; 
lean_dec(v___y_1041_);
v___x_1045_ = lean_box(0);
v___x_1046_ = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(v_head_902_, v___x_1045_);
if (v___x_1046_ == 0)
{
v___y_957_ = v___y_1040_;
v___y_958_ = v___y_1037_;
v___y_959_ = v___y_1038_;
v___y_960_ = v___y_1039_;
v___y_961_ = v___x_1046_;
goto v___jp_956_;
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v_tag_1051_; 
lean_dec_ref(v_arg_922_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v___x_1047_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__15, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__15_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__15);
lean_inc_ref(v___y_1037_);
v___x_1048_ = l_Lean_mkApp3(v___x_1047_, v_arg_921_, v___y_1037_, v___y_1038_);
v___x_1049_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1049_, 0, v___y_1037_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
lean_ctor_set_uint8(v___x_1049_, sizeof(void*)*2, v___y_1036_);
lean_ctor_set_uint8(v___x_1049_, sizeof(void*)*2 + 1, v___y_1040_);
v___x_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1049_);
lean_ctor_set(v___x_1050_, 1, v___y_1039_);
v_tag_1051_ = 0;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
}
}
else
{
uint8_t v_tag_1052_; 
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v_tag_1052_ = 1;
struct lean_results_1 _res = {v___y_1041_, v_tag_1052_};
return _res;
}
}
v___jp_1053_:
{
lean_object* v___y_1059_; uint8_t v___y_1060_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isTrueExpr___redArg(v___y_1056_, v_a_859_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
if (v___y_1060_ == 0)
{
uint8_t v___x_1061_; 
v___x_1061_ = lean_unbox(v___y_1059_);
if (v___x_1061_ == 0)
{
uint8_t v___x_1062_; 
v___x_1062_ = lean_unbox(v___y_1059_);
lean_dec(v___y_1059_);
v___y_940_ = v___y_1054_;
v___y_941_ = v___y_1058_;
v___y_942_ = v___y_1056_;
v___y_943_ = v___y_1057_;
v___y_944_ = v___x_1062_;
goto v___jp_939_;
}
else
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
lean_dec(v___y_1059_);
v___x_1063_ = lean_box(0);
v___x_1064_ = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___lam__0(v_head_902_, v___x_1063_);
if (v___x_1064_ == 0)
{
v___y_940_ = v___y_1054_;
v___y_941_ = v___y_1058_;
v___y_942_ = v___y_1056_;
v___y_943_ = v___y_1057_;
v___y_944_ = v___x_1064_;
goto v___jp_939_;
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; uint8_t v_tag_1069_; 
lean_dec_ref(v___y_1056_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v___x_1065_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__18, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__18_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___closed__18);
lean_inc_ref(v_arg_921_);
v___x_1066_ = l_Lean_mkApp3(v___x_1065_, v_arg_922_, v_arg_921_, v___y_1054_);
v___x_1067_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1067_, 0, v_arg_921_);
lean_ctor_set(v___x_1067_, 1, v___x_1066_);
lean_ctor_set_uint8(v___x_1067_, sizeof(void*)*2, v___y_1055_);
lean_ctor_set_uint8(v___x_1067_, sizeof(void*)*2 + 1, v___y_1058_);
v___x_1068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1067_);
lean_ctor_set(v___x_1068_, 1, v___y_1057_);
v_tag_1069_ = 0;
struct lean_results_1 _res = {v___x_1068_, v_tag_1069_};
return _res;
}
}
}
else
{
uint8_t v_tag_1070_; 
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec_ref(v___y_1054_);
lean_dec_ref(v_arg_922_);
lean_dec_ref(v_arg_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_head_902_);
v_tag_1070_ = 1;
struct lean_results_1 _res = {v___y_1059_, v_tag_1070_};
return _res;
}
}
}
}
}
v___jp_904_:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v_tag_913_; 
v___x_910_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_910_, 0, v___y_907_);
lean_ctor_set(v___x_910_, 1, v___y_908_);
lean_ctor_set_uint8(v___x_910_, sizeof(void*)*2, v___y_905_);
lean_ctor_set_uint8(v___x_910_, sizeof(void*)*2 + 1, v___y_909_);
v___x_911_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_911_, 0, v_head_902_);
lean_ctor_set(v___x_911_, 1, v___y_906_);
v___x_912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_912_, 0, v___x_910_);
lean_ctor_set(v___x_912_, 1, v___x_911_);
v_tag_913_ = 0;
struct lean_results_1 _res = {v___x_912_, v_tag_913_};
return _res;
}
}
else
{
lean_object* v___x_896_; 
lean_inc(v_a_864_);
lean_inc_ref(v_a_863_);
lean_inc(v_a_862_);
lean_inc_ref(v_a_861_);
lean_inc(v_a_860_);
lean_inc_ref(v_a_859_);
lean_inc(v_a_858_);
lean_inc_ref(v_a_857_);
lean_inc(v_a_856_);
v___x_896_ = lean_apply_11(v_simpBody_855_, v_e_853_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, lean_box(0));
if (lean_ptr_tag(v___x_896_) == 0)
{
lean_object* v_a_897_; lean_object* v___x_898_; uint8_t v_tag_899_; 
v_a_897_ = lean_ctor_get(v___x_896_, 0);
lean_inc(v_a_897_);
lean_dec_ref_known(v___x_896_, 1);
v___x_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_898_, 0, v_a_897_);
lean_ctor_set(v___x_898_, 1, v_infos_854_);
v_tag_899_ = 0;
struct lean_results_1 _res = {v___x_898_, v_tag_899_};
return _res;
}
else
{
lean_object* v_a_900_; uint8_t v_tag_901_; 
v_a_900_ = lean_ctor_get(v___x_896_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_896_, 1);
v_tag_901_ = 1;
struct lean_results_1 _res = {v_a_900_, v_tag_901_};
return _res;
}
}
v___jp_866_:
{
lean_object* v___x_872_; lean_object* v___x_873_; uint8_t v_tag_874_; 
v___x_872_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_872_, 0, v___y_867_);
lean_ctor_set(v___x_872_, 1, v___y_869_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*2, v___y_868_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*2 + 1, v___y_871_);
v___x_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_873_, 0, v___x_872_);
lean_ctor_set(v___x_873_, 1, v___y_870_);
v_tag_874_ = 0;
struct lean_results_1 _res = {v___x_873_, v_tag_874_};
return _res;
}
v___jp_875_:
{
lean_object* v___x_877_; lean_object* v___x_878_; uint8_t v_tag_879_; 
v___x_877_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_876_);
v___x_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
lean_ctor_set(v___x_878_, 1, v_infos_854_);
v_tag_879_ = 0;
struct lean_results_1 _res = {v___x_878_, v_tag_879_};
return _res;
}
v___jp_880_:
{
lean_object* v___x_890_; 
lean_inc(v___y_889_);
lean_inc_ref(v___y_888_);
lean_inc(v___y_887_);
lean_inc_ref(v___y_886_);
lean_inc(v___y_885_);
lean_inc_ref(v___y_884_);
lean_inc(v___y_883_);
lean_inc_ref(v___y_882_);
lean_inc(v___y_881_);
v___x_890_ = lean_apply_11(v_simpBody_855_, v_e_853_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, lean_box(0));
if (lean_ptr_tag(v___x_890_) == 0)
{
lean_object* v_a_891_; lean_object* v___x_892_; uint8_t v_tag_893_; 
v_a_891_ = lean_ctor_get(v___x_890_, 0);
lean_inc(v_a_891_);
lean_dec_ref_known(v___x_890_, 1);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v_a_891_);
lean_ctor_set(v___x_892_, 1, v_infos_854_);
v_tag_893_ = 0;
struct lean_results_1 _res = {v___x_892_, v_tag_893_};
return _res;
}
else
{
lean_object* v_a_894_; uint8_t v_tag_895_; 
lean_dec(v_infos_854_);
v_a_894_ = lean_ctor_get(v___x_890_, 0);
lean_inc(v_a_894_);
lean_dec_ref_known(v___x_890_, 1);
v_tag_895_ = 1;
struct lean_results_1 _res = {v_a_894_, v_tag_895_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows___boxed(lean_object* v_e_1173_, lean_object* v_infos_1174_, lean_object* v_simpBody_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_){
_start:
{
lean_object* v_res_1186_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows(v_e_1173_, v_infos_1174_, v_simpBody_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v_res_1186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1186_, 0, _res.v0);
}
lean_dec(v_a_1184_);
lean_dec_ref(v_a_1183_);
lean_dec(v_a_1182_);
lean_dec_ref(v_a_1181_);
lean_dec(v_a_1180_);
lean_dec_ref(v_a_1179_);
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
lean_dec(v_a_1176_);
return v_res_1186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0(lean_object* v_f_1187_, lean_object* v_a_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___redArg(v_f_1187_, v_a_1188_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0___boxed(lean_object* v_f_1201_, lean_object* v_a_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
lean_object* v_res_1213_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0_spec__0(v_f_1201_, v_a_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
v_res_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1213_, 0, _res.v0);
}
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v___y_1207_);
lean_dec_ref(v___y_1206_);
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
lean_dec(v___y_1203_);
return v_res_1213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpArrowTelescope(lean_object* v_simpBody_1221_, lean_object* v_e_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
uint8_t v___x_1233_; 
v___x_1233_ = l_Lean_Expr_isArrow(v_e_1222_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; uint8_t v_tag_1235_; 
lean_dec_ref(v_e_1222_);
lean_dec_ref(v_simpBody_1221_);
v___x_1234_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1234_, 0, v___x_1233_);
lean_ctor_set_uint8(v___x_1234_, 1, v___x_1233_);
v_tag_1235_ = 0;
struct lean_results_1 _res = {v___x_1234_, v_tag_1235_};
return _res;
}
else
{
lean_object* v___y_1236_; uint8_t v___y_1237_; 
lean_inc_ref(v_e_1222_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow(v_e_1222_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_object* v_arrow_1238_; lean_object* v_infos_1239_; lean_object* v_v_1240_; lean_object* v___y_1241_; uint8_t v___y_1242_; 
v_arrow_1238_ = lean_ctor_get(v___y_1236_, 0);
lean_inc_ref_n(v_arrow_1238_, 2);
v_infos_1239_ = lean_ctor_get(v___y_1236_, 1);
lean_inc(v_infos_1239_);
v_v_1240_ = lean_ctor_get(v___y_1236_, 2);
lean_inc(v_v_1240_);
lean_dec(v___y_1236_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows(v_arrow_1238_, v_infos_1239_, v_simpBody_1221_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
lean_object* v_fst_1243_; 
v_fst_1243_ = lean_ctor_get(v___y_1241_, 0);
lean_inc(v_fst_1243_);
if (lean_obj_tag(v_fst_1243_) == 0)
{
uint8_t v_contextDependent_1244_; lean_object* v___x_1245_; uint8_t v_tag_1246_; 
lean_dec(v___y_1241_);
lean_dec(v_v_1240_);
lean_dec_ref(v_arrow_1238_);
lean_dec_ref(v_e_1222_);
v_contextDependent_1244_ = lean_ctor_get_uint8(v_fst_1243_, 1);
lean_dec_ref_known(v_fst_1243_, 0);
v___x_1245_ = l_Lean_Meta_Sym_Simp_mkRflResult(v___x_1233_, v_contextDependent_1244_);
v_tag_1246_ = 0;
struct lean_results_1 _res = {v___x_1245_, v_tag_1246_};
return _res;
}
else
{
lean_object* v_snd_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1279_; 
v_snd_1247_ = lean_ctor_get(v___y_1241_, 1);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___y_1241_);
if (v_isSharedCheck_1279_ == 0)
{
lean_object* v_unused_1280_; 
v_unused_1280_ = lean_ctor_get(v___y_1241_, 0);
lean_dec(v_unused_1280_);
v___x_1249_ = v___y_1241_;
v_isShared_1250_ = v_isSharedCheck_1279_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_snd_1247_);
lean_dec(v___y_1241_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1279_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
lean_object* v_e_x27_1251_; lean_object* v_proof_1252_; uint8_t v_contextDependent_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1278_; 
v_e_x27_1251_ = lean_ctor_get(v_fst_1243_, 0);
v_proof_1252_ = lean_ctor_get(v_fst_1243_, 1);
v_contextDependent_1253_ = lean_ctor_get_uint8(v_fst_1243_, sizeof(void*)*2 + 1);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_fst_1243_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1255_ = v_fst_1243_;
v_isShared_1256_ = v_isSharedCheck_1278_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_proof_1252_);
lean_inc(v_e_x27_1251_);
lean_dec(v_fst_1243_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1278_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___y_1257_; uint8_t v___y_1258_; 
lean_inc_ref(v_e_x27_1251_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toForall(v_e_x27_1251_, v_snd_1247_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1264_; 
lean_inc(v_v_1240_);
v___x_1259_ = l_Lean_mkSort(v_v_1240_);
v___x_1260_ = l_Lean_Level_succ___override(v_v_1240_);
v___x_1261_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__1));
v___x_1262_ = lean_box(0);
if (v_isShared_1250_ == 0)
{
lean_ctor_set_tag(v___x_1249_, 1);
lean_ctor_set(v___x_1249_, 1, v___x_1262_);
lean_ctor_set(v___x_1249_, 0, v___x_1260_);
v___x_1264_ = v___x_1249_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v___x_1262_);
v___x_1264_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1273_; 
lean_inc_ref(v___x_1264_);
v___x_1265_ = l_Lean_mkConst(v___x_1261_, v___x_1264_);
v___x_1266_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrowTelescope___closed__2));
v___x_1267_ = l_Lean_mkConst(v___x_1266_, v___x_1264_);
lean_inc_ref(v_arrow_1238_);
lean_inc_ref_n(v___x_1259_, 3);
lean_inc_ref(v___x_1267_);
v___x_1268_ = l_Lean_mkAppB(v___x_1267_, v___x_1259_, v_arrow_1238_);
lean_inc_ref(v_e_x27_1251_);
lean_inc_ref(v_e_1222_);
lean_inc_ref(v___x_1265_);
v___x_1269_ = l_Lean_mkApp6(v___x_1265_, v___x_1259_, v_e_1222_, v_arrow_1238_, v_e_x27_1251_, v___x_1268_, v_proof_1252_);
lean_inc_n(v___y_1257_, 2);
v___x_1270_ = l_Lean_mkAppB(v___x_1267_, v___x_1259_, v___y_1257_);
v___x_1271_ = l_Lean_mkApp6(v___x_1265_, v___x_1259_, v_e_1222_, v_e_x27_1251_, v___y_1257_, v___x_1269_, v___x_1270_);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 1, v___x_1271_);
lean_ctor_set(v___x_1255_, 0, v___y_1257_);
v___x_1273_ = v___x_1255_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___y_1257_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v___x_1271_);
lean_ctor_set_uint8(v_reuseFailAlloc_1275_, sizeof(void*)*2 + 1, v_contextDependent_1253_);
v___x_1273_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
uint8_t v_tag_1274_; 
lean_ctor_set_uint8(v___x_1273_, sizeof(void*)*2, v___x_1233_);
v_tag_1274_ = 0;
struct lean_results_1 _res = {v___x_1273_, v_tag_1274_};
return _res;
}
}
}
else
{
uint8_t v_tag_1277_; 
lean_del_object(v___x_1255_);
lean_dec_ref(v_proof_1252_);
lean_dec_ref(v_e_x27_1251_);
lean_del_object(v___x_1249_);
lean_dec(v_v_1240_);
lean_dec_ref(v_arrow_1238_);
lean_dec_ref(v_e_1222_);
v_tag_1277_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1277_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1281_; 
lean_dec(v_v_1240_);
lean_dec_ref(v_arrow_1238_);
lean_dec_ref(v_e_1222_);
v_tag_1281_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1281_};
return _res;
}
}
else
{
uint8_t v_tag_1282_; 
lean_dec_ref(v_e_1222_);
lean_dec_ref(v_simpBody_1221_);
v_tag_1282_ = 1;
struct lean_results_1 _res = {v___y_1236_, v_tag_1282_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpArrowTelescope___boxed(lean_object* v_simpBody_1283_, lean_object* v_e_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_res_1295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpArrowTelescope(v_simpBody_1283_, v_e_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
v_res_1295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1295_, 0, _res.v0);
}
lean_dec(v_a_1293_);
lean_dec_ref(v_a_1292_);
lean_dec(v_a_1291_);
lean_dec_ref(v_a_1290_);
lean_dec(v_a_1289_);
lean_dec_ref(v_a_1288_);
lean_dec(v_a_1287_);
lean_dec_ref(v_a_1286_);
lean_dec(v_a_1285_);
return v_res_1295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(lean_object* v_x_1296_, uint8_t v_bi_1297_, lean_object* v_t_1298_, lean_object* v_b_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___y_1308_; lean_object* v___x_1312_; uint8_t v_debug_1313_; 
v___x_1312_ = lean_st_ref_get(v___y_1301_);
v_debug_1313_ = lean_ctor_get_uint8(v___x_1312_, sizeof(void*)*13);
lean_dec(v___x_1312_);
if (v_debug_1313_ == 0)
{
v___y_1308_ = v___y_1301_;
goto v___jp_1307_;
}
else
{
lean_object* v___y_1314_; uint8_t v___y_1315_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1298_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1314_ = _res.v0;
v___y_1315_ = _res.v1;
}
if (v___y_1315_ == 0)
{
lean_object* v___y_1316_; uint8_t v___y_1317_; 
lean_dec(v___y_1314_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1316_ = _res.v0;
v___y_1317_ = _res.v1;
}
if (v___y_1317_ == 0)
{
lean_dec(v___y_1316_);
v___y_1308_ = v___y_1301_;
goto v___jp_1307_;
}
else
{
uint8_t v_tag_1318_; 
lean_dec_ref(v_b_1299_);
lean_dec_ref(v_t_1298_);
lean_dec(v_x_1296_);
v_tag_1318_ = 1;
struct lean_results_1 _res = {v___y_1316_, v_tag_1318_};
return _res;
}
}
else
{
uint8_t v_tag_1319_; 
lean_dec_ref(v_b_1299_);
lean_dec_ref(v_t_1298_);
lean_dec(v_x_1296_);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v___y_1314_, v_tag_1319_};
return _res;
}
}
v___jp_1307_:
{
lean_object* v___x_1309_; 
v___x_1309_ = l_Lean_Expr_forallE___override(v_x_1296_, v_t_1298_, v_b_1299_, v_bi_1297_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1309_, v___y_1308_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg___boxed(lean_object* v_x_1320_, lean_object* v_bi_1321_, lean_object* v_t_1322_, lean_object* v_b_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
uint8_t v_bi_boxed_1331_; lean_object* v_res_1332_; 
v_bi_boxed_1331_ = lean_unbox(v_bi_1321_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_x_1320_, v_bi_boxed_1331_, v_t_1322_, v_b_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1332_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
return v_res_1332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0(lean_object* v_x_1333_, uint8_t v_bi_1334_, lean_object* v_t_1335_, lean_object* v_b_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_x_1333_, v_bi_1334_, v_t_1335_, v_b_1336_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___boxed(lean_object* v_x_1349_, lean_object* v_bi_1350_, lean_object* v_t_1351_, lean_object* v_b_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
uint8_t v_bi_boxed_1363_; lean_object* v_res_1364_; 
v_bi_boxed_1363_ = lean_unbox(v_bi_1350_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0(v_x_1349_, v_bi_boxed_1363_, v_t_1351_, v_b_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
v_res_1364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1364_, 0, _res.v0);
}
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
return v_res_1364_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_instMonadEIO___redArg();
return v___x_1365_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1(lean_object* v_msg_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v_toApplicative_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1449_; 
v___x_1381_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__0, &l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__0);
v___x_1382_ = l_StateRefT_x27_instMonad___redArg(v___x_1381_);
v_toApplicative_1383_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1449_ == 0)
{
lean_object* v_unused_1450_; 
v_unused_1450_ = lean_ctor_get(v___x_1382_, 1);
lean_dec(v_unused_1450_);
v___x_1385_ = v___x_1382_;
v_isShared_1386_ = v_isSharedCheck_1449_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_toApplicative_1383_);
lean_dec(v___x_1382_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1449_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v_toFunctor_1387_; lean_object* v_toSeq_1388_; lean_object* v_toSeqLeft_1389_; lean_object* v_toSeqRight_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1447_; 
v_toFunctor_1387_ = lean_ctor_get(v_toApplicative_1383_, 0);
v_toSeq_1388_ = lean_ctor_get(v_toApplicative_1383_, 2);
v_toSeqLeft_1389_ = lean_ctor_get(v_toApplicative_1383_, 3);
v_toSeqRight_1390_ = lean_ctor_get(v_toApplicative_1383_, 4);
v_isSharedCheck_1447_ = !lean_is_exclusive(v_toApplicative_1383_);
if (v_isSharedCheck_1447_ == 0)
{
lean_object* v_unused_1448_; 
v_unused_1448_ = lean_ctor_get(v_toApplicative_1383_, 1);
lean_dec(v_unused_1448_);
v___x_1392_ = v_toApplicative_1383_;
v_isShared_1393_ = v_isSharedCheck_1447_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_toSeqRight_1390_);
lean_inc(v_toSeqLeft_1389_);
lean_inc(v_toSeq_1388_);
lean_inc(v_toFunctor_1387_);
lean_dec(v_toApplicative_1383_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1447_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___f_1394_; lean_object* v___f_1395_; lean_object* v___f_1396_; lean_object* v___f_1397_; lean_object* v___x_1398_; lean_object* v___f_1399_; lean_object* v___f_1400_; lean_object* v___f_1401_; lean_object* v___x_1403_; 
v___f_1394_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__1));
v___f_1395_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1387_);
v___f_1396_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1396_, 0, v_toFunctor_1387_);
v___f_1397_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1397_, 0, v_toFunctor_1387_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___f_1396_);
lean_ctor_set(v___x_1398_, 1, v___f_1397_);
v___f_1399_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1399_, 0, v_toSeqRight_1390_);
v___f_1400_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1400_, 0, v_toSeqLeft_1389_);
v___f_1401_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1401_, 0, v_toSeq_1388_);
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 4, v___f_1399_);
lean_ctor_set(v___x_1392_, 3, v___f_1400_);
lean_ctor_set(v___x_1392_, 2, v___f_1401_);
lean_ctor_set(v___x_1392_, 1, v___f_1394_);
lean_ctor_set(v___x_1392_, 0, v___x_1398_);
v___x_1403_ = v___x_1392_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1446_, 1, v___f_1394_);
lean_ctor_set(v_reuseFailAlloc_1446_, 2, v___f_1401_);
lean_ctor_set(v_reuseFailAlloc_1446_, 3, v___f_1400_);
lean_ctor_set(v_reuseFailAlloc_1446_, 4, v___f_1399_);
v___x_1403_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
lean_object* v___x_1405_; 
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 1, v___f_1395_);
lean_ctor_set(v___x_1385_, 0, v___x_1403_);
v___x_1405_ = v___x_1385_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1403_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v___f_1395_);
v___x_1405_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
lean_object* v___x_1406_; lean_object* v_toApplicative_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1443_; 
v___x_1406_ = l_StateRefT_x27_instMonad___redArg(v___x_1405_);
v_toApplicative_1407_ = lean_ctor_get(v___x_1406_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1406_);
if (v_isSharedCheck_1443_ == 0)
{
lean_object* v_unused_1444_; 
v_unused_1444_ = lean_ctor_get(v___x_1406_, 1);
lean_dec(v_unused_1444_);
v___x_1409_ = v___x_1406_;
v_isShared_1410_ = v_isSharedCheck_1443_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_toApplicative_1407_);
lean_dec(v___x_1406_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1443_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v_toFunctor_1411_; lean_object* v_toSeq_1412_; lean_object* v_toSeqLeft_1413_; lean_object* v_toSeqRight_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1441_; 
v_toFunctor_1411_ = lean_ctor_get(v_toApplicative_1407_, 0);
v_toSeq_1412_ = lean_ctor_get(v_toApplicative_1407_, 2);
v_toSeqLeft_1413_ = lean_ctor_get(v_toApplicative_1407_, 3);
v_toSeqRight_1414_ = lean_ctor_get(v_toApplicative_1407_, 4);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_toApplicative_1407_);
if (v_isSharedCheck_1441_ == 0)
{
lean_object* v_unused_1442_; 
v_unused_1442_ = lean_ctor_get(v_toApplicative_1407_, 1);
lean_dec(v_unused_1442_);
v___x_1416_ = v_toApplicative_1407_;
v_isShared_1417_ = v_isSharedCheck_1441_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_toSeqRight_1414_);
lean_inc(v_toSeqLeft_1413_);
lean_inc(v_toSeq_1412_);
lean_inc(v_toFunctor_1411_);
lean_dec(v_toApplicative_1407_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1441_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v___f_1418_; lean_object* v___f_1419_; lean_object* v___f_1420_; lean_object* v___f_1421_; lean_object* v___x_1422_; lean_object* v___f_1423_; lean_object* v___f_1424_; lean_object* v___f_1425_; lean_object* v___x_1427_; 
v___f_1418_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__3));
v___f_1419_ = ((lean_object*)(l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1411_);
v___f_1420_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1420_, 0, v_toFunctor_1411_);
v___f_1421_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1421_, 0, v_toFunctor_1411_);
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___f_1420_);
lean_ctor_set(v___x_1422_, 1, v___f_1421_);
v___f_1423_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1423_, 0, v_toSeqRight_1414_);
v___f_1424_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1424_, 0, v_toSeqLeft_1413_);
v___f_1425_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1425_, 0, v_toSeq_1412_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___f_1423_);
lean_ctor_set(v___x_1416_, 3, v___f_1424_);
lean_ctor_set(v___x_1416_, 2, v___f_1425_);
lean_ctor_set(v___x_1416_, 1, v___f_1418_);
lean_ctor_set(v___x_1416_, 0, v___x_1422_);
v___x_1427_ = v___x_1416_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v___f_1418_);
lean_ctor_set(v_reuseFailAlloc_1440_, 2, v___f_1425_);
lean_ctor_set(v_reuseFailAlloc_1440_, 3, v___f_1424_);
lean_ctor_set(v_reuseFailAlloc_1440_, 4, v___f_1423_);
v___x_1427_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
lean_object* v___x_1429_; 
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___f_1419_);
lean_ctor_set(v___x_1409_, 0, v___x_1427_);
v___x_1429_ = v___x_1409_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v___f_1419_);
v___x_1429_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_23033__overap_1437_; lean_object* v___x_1438_; 
v___x_1430_ = l_StateRefT_x27_instMonad___redArg(v___x_1429_);
v___x_1431_ = l_ReaderT_instMonad___redArg(v___x_1430_);
v___x_1432_ = l_StateRefT_x27_instMonad___redArg(v___x_1431_);
v___x_1433_ = l_ReaderT_instMonad___redArg(v___x_1432_);
v___x_1434_ = l_ReaderT_instMonad___redArg(v___x_1433_);
v___x_1435_ = l_Lean_instInhabitedExpr;
v___x_1436_ = l_instInhabitedOfMonad___redArg(v___x_1434_, v___x_1435_);
v___x_23033__overap_1437_ = lean_panic_fn_borrowed(v___x_1436_, v_msg_1370_);
lean_dec(v___x_1436_);
lean_inc(v___y_1379_);
lean_inc_ref(v___y_1378_);
lean_inc(v___y_1377_);
lean_inc_ref(v___y_1376_);
lean_inc(v___y_1375_);
lean_inc_ref(v___y_1374_);
lean_inc(v___y_1373_);
lean_inc_ref(v___y_1372_);
lean_inc(v___y_1371_);
v___x_1438_ = lean_apply_10(v___x_23033__overap_1437_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1438_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1438_);
lean_dec_ref(v___x_1438_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1___boxed(lean_object* v_msg_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1(v_msg_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_);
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
static lean_object* _init_l_Lean_Meta_Sym_Simp_simpArrow___closed__5(void){
_start:
{
lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1469_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrow___closed__4));
v___x_1470_ = lean_unsigned_to_nat(31u);
v___x_1471_ = lean_unsigned_to_nat(160u);
v___x_1472_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrow___closed__3));
v___x_1473_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrow___closed__2));
v___x_1474_ = l_mkPanicMessageWithDecl(v___x_1473_, v___x_1472_, v___x_1471_, v___x_1470_, v___x_1469_);
return v___x_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpArrow(lean_object* v_e_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_){
_start:
{
uint8_t v___y_1493_; lean_object* v___y_1494_; lean_object* v___y_1495_; uint8_t v___y_1496_; lean_object* v___y_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; uint8_t v___y_1503_; lean_object* v___y_1507_; uint8_t v___y_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; lean_object* v_p_1513_; lean_object* v_q_1514_; lean_object* v___x_1515_; 
v_p_1513_ = l_Lean_Expr_bindingDomain_x21(v_e_1481_);
v_q_1514_ = l_Lean_Expr_bindingBody_x21(v_e_1481_);
lean_inc_ref(v_p_1513_);
v___x_1515_ = lean_sym_simp(v_p_1513_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v___x_1517_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_a_1516_);
lean_dec_ref_known(v___x_1515_, 1);
lean_inc_ref(v_q_1514_);
v___x_1517_ = lean_sym_simp(v_q_1514_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
if (lean_ptr_tag(v___x_1517_) == 0)
{
lean_object* v_a_1518_; uint8_t v___y_1520_; 
v_a_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_a_1518_);
lean_dec_ref_known(v___x_1517_, 1);
if (lean_obj_tag(v_a_1516_) == 0)
{
if (lean_obj_tag(v_a_1518_) == 0)
{
uint8_t v_contextDependent_1523_; 
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_contextDependent_1523_ = lean_ctor_get_uint8(v_a_1516_, 1);
lean_dec_ref_known(v_a_1516_, 0);
if (v_contextDependent_1523_ == 0)
{
uint8_t v_contextDependent_1524_; 
v_contextDependent_1524_ = lean_ctor_get_uint8(v_a_1518_, 1);
lean_dec_ref_known(v_a_1518_, 0);
v___y_1520_ = v_contextDependent_1524_;
goto v___jp_1519_;
}
else
{
lean_dec_ref_known(v_a_1518_, 0);
v___y_1520_ = v_contextDependent_1523_;
goto v___jp_1519_;
}
}
else
{
uint8_t v_contextDependent_1525_; lean_object* v_e_x27_1526_; lean_object* v_proof_1527_; uint8_t v_contextDependent_1528_; lean_object* v___y_1529_; uint8_t v___y_1530_; 
v_contextDependent_1525_ = lean_ctor_get_uint8(v_a_1516_, 1);
lean_dec_ref_known(v_a_1516_, 0);
v_e_x27_1526_ = lean_ctor_get(v_a_1518_, 0);
lean_inc_ref(v_e_x27_1526_);
v_proof_1527_ = lean_ctor_get(v_a_1518_, 1);
lean_inc_ref(v_proof_1527_);
v_contextDependent_1528_ = lean_ctor_get_uint8(v_a_1518_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1518_, 2);
lean_inc_ref(v_p_1513_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_p_1513_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___y_1529_ = _res.v0;
v___y_1530_ = _res.v1;
}
if (v___y_1530_ == 0)
{
lean_object* v___y_1531_; uint8_t v___y_1532_; 
lean_inc_ref(v_q_1514_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_q_1514_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___y_1531_ = _res.v0;
v___y_1532_ = _res.v1;
}
if (v___y_1532_ == 0)
{
lean_object* v_a_1534_; lean_object* v___y_1543_; 
if (lean_ptr_tag(v_e_1481_) == 7)
{
lean_object* v_binderName_1547_; lean_object* v_binderType_1548_; lean_object* v_body_1549_; uint8_t v_binderInfo_1550_; size_t v___x_1551_; size_t v___x_1552_; uint8_t v___x_1553_; 
v_binderName_1547_ = lean_ctor_get(v_e_1481_, 0);
v_binderType_1548_ = lean_ctor_get(v_e_1481_, 1);
v_body_1549_ = lean_ctor_get(v_e_1481_, 2);
v_binderInfo_1550_ = lean_ctor_get_uint8(v_e_1481_, sizeof(void*)*3 + 8);
v___x_1551_ = lean_ptr_addr(v_binderType_1548_);
v___x_1552_ = lean_ptr_addr(v_p_1513_);
v___x_1553_ = lean_usize_dec_eq(v___x_1551_, v___x_1552_);
if (v___x_1553_ == 0)
{
lean_object* v___x_1554_; 
lean_inc(v_binderName_1547_);
lean_dec_ref_known(v_e_1481_, 3);
lean_inc_ref(v_e_x27_1526_);
lean_inc_ref(v_p_1513_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_binderName_1547_, v_binderInfo_1550_, v_p_1513_, v_e_x27_1526_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1554_, 0, _res.v0);
}
v___y_1543_ = v___x_1554_;
goto v___jp_1542_;
}
else
{
size_t v___x_1555_; size_t v___x_1556_; uint8_t v___x_1557_; 
v___x_1555_ = lean_ptr_addr(v_body_1549_);
v___x_1556_ = lean_ptr_addr(v_e_x27_1526_);
v___x_1557_ = lean_usize_dec_eq(v___x_1555_, v___x_1556_);
if (v___x_1557_ == 0)
{
lean_object* v___x_1558_; 
lean_inc(v_binderName_1547_);
lean_dec_ref_known(v_e_1481_, 3);
lean_inc_ref(v_e_x27_1526_);
lean_inc_ref(v_p_1513_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_binderName_1547_, v_binderInfo_1550_, v_p_1513_, v_e_x27_1526_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1558_, 0, _res.v0);
}
v___y_1543_ = v___x_1558_;
goto v___jp_1542_;
}
else
{
v_a_1534_ = v_e_1481_;
goto v___jp_1533_;
}
}
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
lean_dec_ref(v_e_1481_);
v___x_1559_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_simpArrow___closed__5, &l_Lean_Meta_Sym_Simp_simpArrow___closed__5_once, _init_l_Lean_Meta_Sym_Simp_simpArrow___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1(v___x_1559_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1560_, 0, _res.v0);
}
v___y_1543_ = v___x_1560_;
goto v___jp_1542_;
}
v___jp_1533_:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v___x_1535_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrow___closed__1));
v___x_1536_ = lean_box(0);
v___x_1537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___y_1531_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
v___x_1538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___y_1529_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
v___x_1539_ = l_Lean_mkConst(v___x_1535_, v___x_1538_);
v___x_1540_ = l_Lean_mkApp4(v___x_1539_, v_p_1513_, v_q_1514_, v_e_x27_1526_, v_proof_1527_);
v___x_1541_ = 0;
if (v_contextDependent_1525_ == 0)
{
v___y_1493_ = v___x_1541_;
v___y_1494_ = v_a_1534_;
v___y_1495_ = v___x_1540_;
v___y_1496_ = v_contextDependent_1528_;
goto v___jp_1492_;
}
else
{
v___y_1493_ = v___x_1541_;
v___y_1494_ = v_a_1534_;
v___y_1495_ = v___x_1540_;
v___y_1496_ = v_contextDependent_1525_;
goto v___jp_1492_;
}
}
v___jp_1542_:
{
if (lean_ptr_tag(v___y_1543_) == 0)
{
lean_object* v_a_1544_; 
v_a_1544_ = lean_ctor_get(v___y_1543_, 0);
lean_inc(v_a_1544_);
lean_dec_ref_known(v___y_1543_, 1);
v_a_1534_ = v_a_1544_;
goto v___jp_1533_;
}
else
{
lean_object* v_a_1545_; uint8_t v_tag_1546_; 
lean_dec(v___y_1531_);
lean_dec(v___y_1529_);
lean_dec_ref(v_proof_1527_);
lean_dec_ref(v_e_x27_1526_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
v_a_1545_ = lean_ctor_get(v___y_1543_, 0);
lean_inc(v_a_1545_);
lean_dec_ref_known(v___y_1543_, 1);
v_tag_1546_ = 1;
struct lean_results_1 _res = {v_a_1545_, v_tag_1546_};
return _res;
}
}
}
else
{
uint8_t v_tag_1561_; 
lean_dec(v___y_1529_);
lean_dec_ref(v_proof_1527_);
lean_dec_ref(v_e_x27_1526_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_tag_1561_ = 1;
struct lean_results_1 _res = {v___y_1531_, v_tag_1561_};
return _res;
}
}
else
{
uint8_t v_tag_1562_; 
lean_dec_ref(v_proof_1527_);
lean_dec_ref(v_e_x27_1526_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_tag_1562_ = 1;
struct lean_results_1 _res = {v___y_1529_, v_tag_1562_};
return _res;
}
}
}
else
{
if (lean_obj_tag(v_a_1518_) == 0)
{
lean_object* v_e_x27_1563_; lean_object* v_proof_1564_; uint8_t v_contextDependent_1565_; uint8_t v_contextDependent_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; 
v_e_x27_1563_ = lean_ctor_get(v_a_1516_, 0);
lean_inc_ref(v_e_x27_1563_);
v_proof_1564_ = lean_ctor_get(v_a_1516_, 1);
lean_inc_ref(v_proof_1564_);
v_contextDependent_1565_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1516_, 2);
v_contextDependent_1566_ = lean_ctor_get_uint8(v_a_1518_, 1);
lean_dec_ref_known(v_a_1518_, 0);
lean_inc_ref(v_p_1513_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_p_1513_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
if (v___y_1568_ == 0)
{
lean_object* v___y_1569_; uint8_t v___y_1570_; 
lean_inc_ref(v_q_1514_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_q_1514_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___y_1569_ = _res.v0;
v___y_1570_ = _res.v1;
}
if (v___y_1570_ == 0)
{
lean_object* v_a_1572_; lean_object* v___y_1581_; 
if (lean_ptr_tag(v_e_1481_) == 7)
{
lean_object* v_binderName_1585_; lean_object* v_binderType_1586_; lean_object* v_body_1587_; uint8_t v_binderInfo_1588_; size_t v___x_1589_; size_t v___x_1590_; uint8_t v___x_1591_; 
v_binderName_1585_ = lean_ctor_get(v_e_1481_, 0);
v_binderType_1586_ = lean_ctor_get(v_e_1481_, 1);
v_body_1587_ = lean_ctor_get(v_e_1481_, 2);
v_binderInfo_1588_ = lean_ctor_get_uint8(v_e_1481_, sizeof(void*)*3 + 8);
v___x_1589_ = lean_ptr_addr(v_binderType_1586_);
v___x_1590_ = lean_ptr_addr(v_e_x27_1563_);
v___x_1591_ = lean_usize_dec_eq(v___x_1589_, v___x_1590_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; 
lean_inc(v_binderName_1585_);
lean_dec_ref_known(v_e_1481_, 3);
lean_inc_ref(v_q_1514_);
lean_inc_ref(v_e_x27_1563_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_binderName_1585_, v_binderInfo_1588_, v_e_x27_1563_, v_q_1514_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1592_, 0, _res.v0);
}
v___y_1581_ = v___x_1592_;
goto v___jp_1580_;
}
else
{
size_t v___x_1593_; size_t v___x_1594_; uint8_t v___x_1595_; 
v___x_1593_ = lean_ptr_addr(v_body_1587_);
v___x_1594_ = lean_ptr_addr(v_q_1514_);
v___x_1595_ = lean_usize_dec_eq(v___x_1593_, v___x_1594_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; 
lean_inc(v_binderName_1585_);
lean_dec_ref_known(v_e_1481_, 3);
lean_inc_ref(v_q_1514_);
lean_inc_ref(v_e_x27_1563_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_binderName_1585_, v_binderInfo_1588_, v_e_x27_1563_, v_q_1514_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1596_, 0, _res.v0);
}
v___y_1581_ = v___x_1596_;
goto v___jp_1580_;
}
else
{
v_a_1572_ = v_e_1481_;
goto v___jp_1571_;
}
}
}
else
{
lean_object* v___x_1597_; lean_object* v___x_1598_; 
lean_dec_ref(v_e_1481_);
v___x_1597_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_simpArrow___closed__5, &l_Lean_Meta_Sym_Simp_simpArrow___closed__5_once, _init_l_Lean_Meta_Sym_Simp_simpArrow___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1(v___x_1597_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1598_, 0, _res.v0);
}
v___y_1581_ = v___x_1598_;
goto v___jp_1580_;
}
v___jp_1571_:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1573_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrow___closed__7));
v___x_1574_ = lean_box(0);
v___x_1575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___y_1569_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___y_1567_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v___x_1577_ = l_Lean_mkConst(v___x_1573_, v___x_1576_);
v___x_1578_ = l_Lean_mkApp4(v___x_1577_, v_p_1513_, v_e_x27_1563_, v_q_1514_, v_proof_1564_);
v___x_1579_ = 0;
if (v_contextDependent_1565_ == 0)
{
v___y_1500_ = v_a_1572_;
v___y_1501_ = v___x_1578_;
v___y_1502_ = v___x_1579_;
v___y_1503_ = v_contextDependent_1566_;
goto v___jp_1499_;
}
else
{
v___y_1500_ = v_a_1572_;
v___y_1501_ = v___x_1578_;
v___y_1502_ = v___x_1579_;
v___y_1503_ = v_contextDependent_1565_;
goto v___jp_1499_;
}
}
v___jp_1580_:
{
if (lean_ptr_tag(v___y_1581_) == 0)
{
lean_object* v_a_1582_; 
v_a_1582_ = lean_ctor_get(v___y_1581_, 0);
lean_inc(v_a_1582_);
lean_dec_ref_known(v___y_1581_, 1);
v_a_1572_ = v_a_1582_;
goto v___jp_1571_;
}
else
{
lean_object* v_a_1583_; uint8_t v_tag_1584_; 
lean_dec(v___y_1569_);
lean_dec(v___y_1567_);
lean_dec_ref(v_proof_1564_);
lean_dec_ref(v_e_x27_1563_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
v_a_1583_ = lean_ctor_get(v___y_1581_, 0);
lean_inc(v_a_1583_);
lean_dec_ref_known(v___y_1581_, 1);
v_tag_1584_ = 1;
struct lean_results_1 _res = {v_a_1583_, v_tag_1584_};
return _res;
}
}
}
else
{
uint8_t v_tag_1599_; 
lean_dec(v___y_1567_);
lean_dec_ref(v_proof_1564_);
lean_dec_ref(v_e_x27_1563_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_tag_1599_ = 1;
struct lean_results_1 _res = {v___y_1569_, v_tag_1599_};
return _res;
}
}
else
{
uint8_t v_tag_1600_; 
lean_dec_ref(v_proof_1564_);
lean_dec_ref(v_e_x27_1563_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_tag_1600_ = 1;
struct lean_results_1 _res = {v___y_1567_, v_tag_1600_};
return _res;
}
}
else
{
lean_object* v_e_x27_1601_; lean_object* v_proof_1602_; uint8_t v_contextDependent_1603_; lean_object* v_e_x27_1604_; lean_object* v_proof_1605_; uint8_t v_contextDependent_1606_; lean_object* v___y_1607_; uint8_t v___y_1608_; 
v_e_x27_1601_ = lean_ctor_get(v_a_1516_, 0);
lean_inc_ref(v_e_x27_1601_);
v_proof_1602_ = lean_ctor_get(v_a_1516_, 1);
lean_inc_ref(v_proof_1602_);
v_contextDependent_1603_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1516_, 2);
v_e_x27_1604_ = lean_ctor_get(v_a_1518_, 0);
lean_inc_ref(v_e_x27_1604_);
v_proof_1605_ = lean_ctor_get(v_a_1518_, 1);
lean_inc_ref(v_proof_1605_);
v_contextDependent_1606_ = lean_ctor_get_uint8(v_a_1518_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1518_, 2);
lean_inc_ref(v_p_1513_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_p_1513_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
if (v___y_1608_ == 0)
{
lean_object* v___y_1609_; uint8_t v___y_1610_; 
lean_inc_ref(v_q_1514_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_q_1514_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___y_1609_ = _res.v0;
v___y_1610_ = _res.v1;
}
if (v___y_1610_ == 0)
{
lean_object* v_a_1612_; lean_object* v___y_1621_; 
if (lean_ptr_tag(v_e_1481_) == 7)
{
lean_object* v_binderName_1625_; lean_object* v_binderType_1626_; lean_object* v_body_1627_; uint8_t v_binderInfo_1628_; size_t v___x_1629_; size_t v___x_1630_; uint8_t v___x_1631_; 
v_binderName_1625_ = lean_ctor_get(v_e_1481_, 0);
v_binderType_1626_ = lean_ctor_get(v_e_1481_, 1);
v_body_1627_ = lean_ctor_get(v_e_1481_, 2);
v_binderInfo_1628_ = lean_ctor_get_uint8(v_e_1481_, sizeof(void*)*3 + 8);
v___x_1629_ = lean_ptr_addr(v_binderType_1626_);
v___x_1630_ = lean_ptr_addr(v_e_x27_1601_);
v___x_1631_ = lean_usize_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; 
lean_inc(v_binderName_1625_);
lean_dec_ref_known(v_e_1481_, 3);
lean_inc_ref(v_e_x27_1604_);
lean_inc_ref(v_e_x27_1601_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_binderName_1625_, v_binderInfo_1628_, v_e_x27_1601_, v_e_x27_1604_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1632_, 0, _res.v0);
}
v___y_1621_ = v___x_1632_;
goto v___jp_1620_;
}
else
{
size_t v___x_1633_; size_t v___x_1634_; uint8_t v___x_1635_; 
v___x_1633_ = lean_ptr_addr(v_body_1627_);
v___x_1634_ = lean_ptr_addr(v_e_x27_1604_);
v___x_1635_ = lean_usize_dec_eq(v___x_1633_, v___x_1634_);
if (v___x_1635_ == 0)
{
lean_object* v___x_1636_; 
lean_inc(v_binderName_1625_);
lean_dec_ref_known(v_e_1481_, 3);
lean_inc_ref(v_e_x27_1604_);
lean_inc_ref(v_e_x27_1601_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_Simp_simpArrow_spec__0___redArg(v_binderName_1625_, v_binderInfo_1628_, v_e_x27_1601_, v_e_x27_1604_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1636_, 0, _res.v0);
}
v___y_1621_ = v___x_1636_;
goto v___jp_1620_;
}
else
{
v_a_1612_ = v_e_1481_;
goto v___jp_1611_;
}
}
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
lean_dec_ref(v_e_1481_);
v___x_1637_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_simpArrow___closed__5, &l_Lean_Meta_Sym_Simp_simpArrow___closed__5_once, _init_l_Lean_Meta_Sym_Simp_simpArrow___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_Simp_simpArrow_spec__1(v___x_1637_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_);
v___x_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1638_, 0, _res.v0);
}
v___y_1621_ = v___x_1638_;
goto v___jp_1620_;
}
v___jp_1611_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; uint8_t v___x_1619_; 
v___x_1613_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpArrow___closed__9));
v___x_1614_ = lean_box(0);
v___x_1615_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1615_, 0, v___y_1609_);
lean_ctor_set(v___x_1615_, 1, v___x_1614_);
v___x_1616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1616_, 0, v___y_1607_);
lean_ctor_set(v___x_1616_, 1, v___x_1615_);
v___x_1617_ = l_Lean_mkConst(v___x_1613_, v___x_1616_);
v___x_1618_ = l_Lean_mkApp6(v___x_1617_, v_p_1513_, v_e_x27_1601_, v_q_1514_, v_e_x27_1604_, v_proof_1602_, v_proof_1605_);
v___x_1619_ = 0;
if (v_contextDependent_1603_ == 0)
{
v___y_1507_ = v_a_1612_;
v___y_1508_ = v___x_1619_;
v___y_1509_ = v___x_1618_;
v___y_1510_ = v_contextDependent_1606_;
goto v___jp_1506_;
}
else
{
v___y_1507_ = v_a_1612_;
v___y_1508_ = v___x_1619_;
v___y_1509_ = v___x_1618_;
v___y_1510_ = v_contextDependent_1603_;
goto v___jp_1506_;
}
}
v___jp_1620_:
{
if (lean_ptr_tag(v___y_1621_) == 0)
{
lean_object* v_a_1622_; 
v_a_1622_ = lean_ctor_get(v___y_1621_, 0);
lean_inc(v_a_1622_);
lean_dec_ref_known(v___y_1621_, 1);
v_a_1612_ = v_a_1622_;
goto v___jp_1611_;
}
else
{
lean_object* v_a_1623_; uint8_t v_tag_1624_; 
lean_dec(v___y_1609_);
lean_dec(v___y_1607_);
lean_dec_ref(v_proof_1605_);
lean_dec_ref(v_e_x27_1604_);
lean_dec_ref(v_proof_1602_);
lean_dec_ref(v_e_x27_1601_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
v_a_1623_ = lean_ctor_get(v___y_1621_, 0);
lean_inc(v_a_1623_);
lean_dec_ref_known(v___y_1621_, 1);
v_tag_1624_ = 1;
struct lean_results_1 _res = {v_a_1623_, v_tag_1624_};
return _res;
}
}
}
else
{
uint8_t v_tag_1639_; 
lean_dec(v___y_1607_);
lean_dec_ref(v_proof_1605_);
lean_dec_ref(v_e_x27_1604_);
lean_dec_ref(v_proof_1602_);
lean_dec_ref(v_e_x27_1601_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_tag_1639_ = 1;
struct lean_results_1 _res = {v___y_1609_, v_tag_1639_};
return _res;
}
}
else
{
uint8_t v_tag_1640_; 
lean_dec_ref(v_proof_1605_);
lean_dec_ref(v_e_x27_1604_);
lean_dec_ref(v_proof_1602_);
lean_dec_ref(v_e_x27_1601_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
v_tag_1640_ = 1;
struct lean_results_1 _res = {v___y_1607_, v_tag_1640_};
return _res;
}
}
}
v___jp_1519_:
{
lean_object* v___x_1521_; uint8_t v_tag_1522_; 
v___x_1521_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_1520_);
v_tag_1522_ = 0;
struct lean_results_1 _res = {v___x_1521_, v_tag_1522_};
return _res;
}
}
else
{
lean_dec(v_a_1516_);
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1517_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1517_);
lean_dec_ref(v___x_1517_);
return _res;
}
}
else
{
lean_dec_ref(v_q_1514_);
lean_dec_ref(v_p_1513_);
lean_dec_ref(v_e_1481_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1515_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1515_);
lean_dec_ref(v___x_1515_);
return _res;
}
v___jp_1492_:
{
lean_object* v___x_1497_; uint8_t v_tag_1498_; 
v___x_1497_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1497_, 0, v___y_1494_);
lean_ctor_set(v___x_1497_, 1, v___y_1495_);
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*2, v___y_1493_);
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*2 + 1, v___y_1496_);
v_tag_1498_ = 0;
struct lean_results_1 _res = {v___x_1497_, v_tag_1498_};
return _res;
}
v___jp_1499_:
{
lean_object* v___x_1504_; uint8_t v_tag_1505_; 
v___x_1504_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1504_, 0, v___y_1500_);
lean_ctor_set(v___x_1504_, 1, v___y_1501_);
lean_ctor_set_uint8(v___x_1504_, sizeof(void*)*2, v___y_1502_);
lean_ctor_set_uint8(v___x_1504_, sizeof(void*)*2 + 1, v___y_1503_);
v_tag_1505_ = 0;
struct lean_results_1 _res = {v___x_1504_, v_tag_1505_};
return _res;
}
v___jp_1506_:
{
lean_object* v___x_1511_; uint8_t v_tag_1512_; 
v___x_1511_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1511_, 0, v___y_1507_);
lean_ctor_set(v___x_1511_, 1, v___y_1509_);
lean_ctor_set_uint8(v___x_1511_, sizeof(void*)*2, v___y_1508_);
lean_ctor_set_uint8(v___x_1511_, sizeof(void*)*2 + 1, v___y_1510_);
v_tag_1512_ = 0;
struct lean_results_1 _res = {v___x_1511_, v_tag_1512_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpArrow___boxed(lean_object* v_e_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_){
_start:
{
lean_object* v_res_1652_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpArrow(v_e_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_);
v_res_1652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1652_, 0, _res.v0);
}
lean_dec(v_a_1650_);
lean_dec_ref(v_a_1649_);
lean_dec(v_a_1648_);
lean_dec_ref(v_a_1647_);
lean_dec(v_a_1646_);
lean_dec_ref(v_a_1645_);
lean_dec(v_a_1644_);
lean_dec_ref(v_a_1643_);
lean_dec(v_a_1642_);
return v_res_1652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg(lean_object* v_u_1653_, lean_object* v___y_1654_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Lean_Expr_sort___override(v_u_1653_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1656_, v___y_1654_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg___boxed(lean_object* v_u_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg(v_u_1659_, v___y_1660_);
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
lean_dec(v___y_1660_);
return v_res_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0(lean_object* v_u_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg(v_u_1663_, v___y_1665_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___boxed(lean_object* v_u_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_){
_start:
{
lean_object* v_res_1681_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0(v_u_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_);
v_res_1681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1681_, 0, _res.v0);
}
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
return v_res_1681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg(lean_object* v_idx_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Lean_Expr_bvar___override(v_idx_1682_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1685_, v___y_1683_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg___boxed(lean_object* v_idx_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_){
_start:
{
lean_object* v_res_1691_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg(v_idx_1688_, v___y_1689_);
v_res_1691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1691_, 0, _res.v0);
}
lean_dec(v___y_1689_);
return v_res_1691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1(lean_object* v_idx_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg(v_idx_1692_, v___y_1694_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___boxed(lean_object* v_idx_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1(v_idx_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec(v___y_1708_);
lean_dec_ref(v___y_1707_);
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
return v_res_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__2(lean_object* v_x_1711_, uint8_t v_bi_1712_, lean_object* v_t_1713_, lean_object* v_b_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v___y_1723_; lean_object* v___x_1727_; uint8_t v_debug_1728_; 
v___x_1727_ = lean_st_ref_get(v___y_1716_);
v_debug_1728_ = lean_ctor_get_uint8(v___x_1727_, sizeof(void*)*13);
lean_dec(v___x_1727_);
if (v_debug_1728_ == 0)
{
v___y_1723_ = v___y_1716_;
goto v___jp_1722_;
}
else
{
lean_object* v___y_1729_; uint8_t v___y_1730_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1713_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
v___y_1729_ = _res.v0;
v___y_1730_ = _res.v1;
}
if (v___y_1730_ == 0)
{
lean_object* v___y_1731_; uint8_t v___y_1732_; 
lean_dec(v___y_1729_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
if (v___y_1732_ == 0)
{
lean_dec(v___y_1731_);
v___y_1723_ = v___y_1716_;
goto v___jp_1722_;
}
else
{
uint8_t v_tag_1733_; 
lean_dec_ref(v_b_1714_);
lean_dec_ref(v_t_1713_);
lean_dec(v_x_1711_);
v_tag_1733_ = 1;
struct lean_results_1 _res = {v___y_1731_, v_tag_1733_};
return _res;
}
}
else
{
uint8_t v_tag_1734_; 
lean_dec_ref(v_b_1714_);
lean_dec_ref(v_t_1713_);
lean_dec(v_x_1711_);
v_tag_1734_ = 1;
struct lean_results_1 _res = {v___y_1729_, v_tag_1734_};
return _res;
}
}
v___jp_1722_:
{
lean_object* v___x_1724_; 
v___x_1724_ = l_Lean_Expr_lam___override(v_x_1711_, v_t_1713_, v_b_1714_, v_bi_1712_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1724_, v___y_1723_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__2___boxed(lean_object* v_x_1735_, lean_object* v_bi_1736_, lean_object* v_t_1737_, lean_object* v_b_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
uint8_t v_bi_boxed_1746_; lean_object* v_res_1747_; 
v_bi_boxed_1746_ = lean_unbox(v_bi_1736_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__2(v_x_1735_, v_bi_boxed_1746_, v_t_1737_, v_b_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v_res_1747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1747_, 0, _res.v0);
}
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
return v_res_1747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4_spec__5(lean_object* v_f_1748_, lean_object* v_a_u2081_1749_, lean_object* v_a_u2082_1750_, lean_object* v_a_u2083_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
lean_object* v___y_1759_; uint8_t v___y_1760_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1(v_f_1748_, v_a_u2081_1749_, v_a_u2082_1750_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
if (v___y_1760_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v___y_1759_, v_a_u2083_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
}
else
{
lean_dec_ref(v_a_u2083_1751_);
struct lean_results_1 _res = {v___y_1759_, v___y_1760_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4_spec__5___boxed(lean_object* v_f_1763_, lean_object* v_a_u2081_1764_, lean_object* v_a_u2082_1765_, lean_object* v_a_u2083_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
lean_object* v_res_1774_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4_spec__5(v_f_1763_, v_a_u2081_1764_, v_a_u2082_1765_, v_a_u2083_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_);
v_res_1774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1774_, 0, _res.v0);
}
lean_dec(v___y_1772_);
lean_dec_ref(v___y_1771_);
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
return v_res_1774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4(lean_object* v_f_1775_, lean_object* v_a_u2081_1776_, lean_object* v_a_u2082_1777_, lean_object* v_a_u2083_1778_, lean_object* v_a_u2084_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v___y_1787_; uint8_t v___y_1788_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2083___at___00Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4_spec__5(v_f_1775_, v_a_u2081_1776_, v_a_u2082_1777_, v_a_u2083_1778_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v___y_1787_, v_a_u2084_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_);
}
else
{
lean_dec_ref(v_a_u2084_1779_);
struct lean_results_1 _res = {v___y_1787_, v___y_1788_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4___boxed(lean_object* v_f_1791_, lean_object* v_a_u2081_1792_, lean_object* v_a_u2082_1793_, lean_object* v_a_u2083_1794_, lean_object* v_a_u2084_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
lean_object* v_res_1803_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4(v_f_1791_, v_a_u2081_1792_, v_a_u2082_1793_, v_a_u2083_1794_, v_a_u2084_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v_res_1803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1803_, 0, _res.v0);
}
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
return v_res_1803_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3(lean_object* v_f_1804_, lean_object* v_a_u2081_1805_, lean_object* v_a_u2082_1806_, lean_object* v_a_u2083_1807_, lean_object* v_a_u2084_1808_, lean_object* v_a_u2085_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
lean_object* v___y_1817_; uint8_t v___y_1818_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2084___at___00Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3_spec__4(v_f_1804_, v_a_u2081_1805_, v_a_u2082_1806_, v_a_u2083_1807_, v_a_u2084_1808_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
if (v___y_1818_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v___y_1817_, v_a_u2085_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
}
else
{
lean_dec_ref(v_a_u2085_1809_);
struct lean_results_1 _res = {v___y_1817_, v___y_1818_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3___boxed(lean_object* v_f_1821_, lean_object* v_a_u2081_1822_, lean_object* v_a_u2082_1823_, lean_object* v_a_u2083_1824_, lean_object* v_a_u2084_1825_, lean_object* v_a_u2085_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v_res_1834_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3(v_f_1821_, v_a_u2081_1822_, v_a_u2082_1823_, v_a_u2083_1824_, v_a_u2084_1825_, v_a_u2085_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_);
v_res_1834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1834_, 0, _res.v0);
}
lean_dec(v___y_1832_);
lean_dec_ref(v___y_1831_);
lean_dec(v___y_1830_);
lean_dec_ref(v___y_1829_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
return v_res_1834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3(lean_object* v_f_1835_, lean_object* v_a_u2081_1836_, lean_object* v_a_u2082_1837_, lean_object* v_a_u2083_1838_, lean_object* v_a_u2084_1839_, lean_object* v_a_u2085_1840_, lean_object* v_a_u2086_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
lean_object* v___y_1849_; uint8_t v___y_1850_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2085___at___00Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3_spec__3(v_f_1835_, v_a_u2081_1836_, v_a_u2082_1837_, v_a_u2083_1838_, v_a_u2084_1839_, v_a_u2085_1840_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v___y_1849_ = _res.v0;
v___y_1850_ = _res.v1;
}
if (v___y_1850_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__1_spec__1(v___y_1849_, v_a_u2086_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
}
else
{
lean_dec_ref(v_a_u2086_1841_);
struct lean_results_1 _res = {v___y_1849_, v___y_1850_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3___boxed(lean_object* v_f_1853_, lean_object* v_a_u2081_1854_, lean_object* v_a_u2082_1855_, lean_object* v_a_u2083_1856_, lean_object* v_a_u2084_1857_, lean_object* v_a_u2085_1858_, lean_object* v_a_u2086_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
lean_object* v_res_1867_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3(v_f_1853_, v_a_u2081_1854_, v_a_u2082_1855_, v_a_u2083_1856_, v_a_u2084_1857_, v_a_u2085_1858_, v_a_u2086_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
v_res_1867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1867_, 0, _res.v0);
}
lean_dec(v___y_1865_);
lean_dec_ref(v___y_1864_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
return v_res_1867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS(lean_object* v_p_u2081_1875_, lean_object* v_p_u2082_1876_, lean_object* v_h_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___y_1888_; uint8_t v___y_1889_; 
v___x_1886_ = lean_unsigned_to_nat(0u);
v___x_1887_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkSortS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__0___redArg(v___x_1887_, v_a_1880_);
v___y_1888_ = _res.v0;
v___y_1889_ = _res.v1;
}
if (v___y_1889_ == 0)
{
lean_object* v___y_1890_; uint8_t v___y_1891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_h_1877_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
if (v___y_1891_ == 0)
{
lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; 
v___x_1892_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__1));
v___x_1893_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3, &l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3_once, _init_l_Lean_Meta_Sym_Simp_mkForallCongrFor___lam__2___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkConstS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_toArrow_spec__0___redArg(v___x_1892_, v___x_1893_, v_a_1880_);
v___y_1894_ = _res.v0;
v___y_1895_ = _res.v1;
}
if (v___y_1895_ == 0)
{
lean_object* v___y_1896_; uint8_t v___y_1897_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__1___redArg(v___x_1886_, v_a_1880_);
v___y_1896_ = _res.v0;
v___y_1897_ = _res.v1;
}
if (v___y_1897_ == 0)
{
lean_object* v___x_1898_; uint8_t v___x_1899_; lean_object* v___y_1900_; uint8_t v___y_1901_; 
v___x_1898_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___closed__3));
v___x_1899_ = 0;
lean_inc(v___y_1888_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__2(v___x_1898_, v___x_1899_, v___y_1888_, v___y_1896_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_);
v___y_1900_ = _res.v0;
v___y_1901_ = _res.v1;
}
if (v___y_1901_ == 0)
{
return l_Lean_Meta_Sym_Internal_mkAppS_u2086___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS_spec__3(v___y_1894_, v___y_1888_, v___y_1900_, v_p_u2082_1876_, v_p_u2081_1875_, v___y_1890_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_);
}
else
{
lean_dec(v___y_1894_);
lean_dec(v___y_1890_);
lean_dec(v___y_1888_);
lean_dec_ref(v_a_1878_);
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_p_u2081_1875_);
struct lean_results_1 _res = {v___y_1900_, v___y_1901_};
return _res;
}
}
else
{
lean_dec(v___y_1894_);
lean_dec(v___y_1890_);
lean_dec(v___y_1888_);
lean_dec_ref(v_a_1878_);
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_p_u2081_1875_);
struct lean_results_1 _res = {v___y_1896_, v___y_1897_};
return _res;
}
}
else
{
lean_dec(v___y_1890_);
lean_dec(v___y_1888_);
lean_dec_ref(v_a_1878_);
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_p_u2081_1875_);
struct lean_results_1 _res = {v___y_1894_, v___y_1895_};
return _res;
}
}
else
{
lean_dec(v___y_1888_);
lean_dec_ref(v_a_1878_);
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_p_u2081_1875_);
struct lean_results_1 _res = {v___y_1890_, v___y_1891_};
return _res;
}
}
else
{
lean_dec_ref(v_a_1878_);
lean_dec_ref(v_h_1877_);
lean_dec_ref(v_p_u2082_1876_);
lean_dec_ref(v_p_u2081_1875_);
struct lean_results_1 _res = {v___y_1888_, v___y_1889_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS___boxed(lean_object* v_p_u2081_1904_, lean_object* v_p_u2082_1905_, lean_object* v_h_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v_res_1915_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS(v_p_u2081_1904_, v_p_u2082_1905_, v_h_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_);
v_res_1915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1915_, 0, _res.v0);
}
lean_dec(v_a_1913_);
lean_dec_ref(v_a_1912_);
lean_dec(v_a_1911_);
lean_dec_ref(v_a_1910_);
lean_dec(v_a_1909_);
lean_dec_ref(v_a_1908_);
return v_res_1915_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1916_; 
v___x_1916_ = l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
return v___x_1916_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1(lean_object* v_msg_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_){
_start:
{
lean_object* v___x_1928_; lean_object* v___x_9366__overap_1929_; lean_object* v___x_1930_; 
v___x_1928_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___closed__0);
v___x_9366__overap_1929_ = lean_panic_fn_borrowed(v___x_1928_, v_msg_1917_);
lean_inc(v___y_1926_);
lean_inc_ref(v___y_1925_);
lean_inc(v___y_1924_);
lean_inc_ref(v___y_1923_);
lean_inc(v___y_1922_);
lean_inc_ref(v___y_1921_);
lean_inc(v___y_1920_);
lean_inc_ref(v___y_1919_);
lean_inc(v___y_1918_);
v___x_1930_ = lean_apply_10(v___x_9366__overap_1929_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1930_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1930_);
lean_dec_ref(v___x_1930_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1___boxed(lean_object* v_msg_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_){
_start:
{
lean_object* v_res_1942_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1(v_msg_1931_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_);
v_res_1942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1942_, 0, _res.v0);
}
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec(v___y_1934_);
lean_dec_ref(v___y_1933_);
lean_dec(v___y_1932_);
return v_res_1942_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0(lean_object* v___y_1943_, lean_object* v_transientCache_1944_, lean_object* v_funext_1945_, lean_object* v_a_x3f_1946_){
_start:
{
lean_object* v___x_1948_; lean_object* v_numSteps_1949_; lean_object* v_persistentCache_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1960_; 
v___x_1948_ = lean_st_ref_take(v___y_1943_);
v_numSteps_1949_ = lean_ctor_get(v___x_1948_, 0);
v_persistentCache_1950_ = lean_ctor_get(v___x_1948_, 1);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_1960_ == 0)
{
lean_object* v_unused_1961_; lean_object* v_unused_1962_; 
v_unused_1961_ = lean_ctor_get(v___x_1948_, 3);
lean_dec(v_unused_1961_);
v_unused_1962_ = lean_ctor_get(v___x_1948_, 2);
lean_dec(v_unused_1962_);
v___x_1952_ = v___x_1948_;
v_isShared_1953_ = v_isSharedCheck_1960_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_persistentCache_1950_);
lean_inc(v_numSteps_1949_);
lean_dec(v___x_1948_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1960_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1954_; lean_object* v___x_1956_; 
v___x_1954_ = lean_box(0);
if (v_isShared_1953_ == 0)
{
lean_ctor_set(v___x_1952_, 3, v_funext_1945_);
lean_ctor_set(v___x_1952_, 2, v_transientCache_1944_);
v___x_1956_ = v___x_1952_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_numSteps_1949_);
lean_ctor_set(v_reuseFailAlloc_1959_, 1, v_persistentCache_1950_);
lean_ctor_set(v_reuseFailAlloc_1959_, 2, v_transientCache_1944_);
lean_ctor_set(v_reuseFailAlloc_1959_, 3, v_funext_1945_);
v___x_1956_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
lean_object* v___x_1957_; uint8_t v_tag_1958_; 
v___x_1957_ = lean_st_ref_put(v___y_1943_, v___x_1956_);
v_tag_1958_ = 0;
struct lean_results_1 _res = {v___x_1954_, v_tag_1958_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0___boxed(lean_object* v___y_1963_, lean_object* v_transientCache_1964_, lean_object* v_funext_1965_, lean_object* v_a_x3f_1966_, lean_object* v___y_1967_){
_start:
{
lean_object* v_res_1968_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0(v___y_1963_, v_transientCache_1964_, v_funext_1965_, v_a_x3f_1966_);
v_res_1968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1968_, 0, _res.v0);
}
lean_dec(v_a_x3f_1966_);
lean_dec(v___y_1963_);
return v_res_1968_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; 
v___x_1972_ = lean_box(0);
v___x_1973_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__1));
v___x_1974_ = l_Lean_mkConst(v___x_1973_, v___x_1972_);
return v___x_1974_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1978_ = lean_box(0);
v___x_1979_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__4));
v___x_1980_ = l_Lean_mkConst(v___x_1979_, v___x_1978_);
return v___x_1980_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1(lean_object* v_binderType_1981_, lean_object* v_p_u2082_1982_, lean_object* v_h_1983_, lean_object* v_body_1984_, lean_object* v_simpBody_1985_, lean_object* v_q_u2081_1986_, lean_object* v_a_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v___x_1998_; lean_object* v_transientCache_1999_; lean_object* v___x_2000_; lean_object* v_funext_2001_; lean_object* v_a_2003_; lean_object* v_a_2009_; lean_object* v___y_2014_; uint8_t v___y_2015_; 
v___x_1998_ = lean_st_ref_get(v___y_1990_);
v_transientCache_1999_ = lean_ctor_get(v___x_1998_, 2);
lean_inc_ref(v_transientCache_1999_);
lean_dec(v___x_1998_);
v___x_2000_ = lean_st_ref_get(v___y_1990_);
v_funext_2001_ = lean_ctor_get(v___x_2000_, 3);
lean_inc_ref(v_funext_2001_);
lean_dec(v___x_2000_);
lean_inc_ref(v_a_1987_);
lean_inc_ref(v_h_1983_);
lean_inc_ref(v_p_u2082_1982_);
lean_inc_ref(v_binderType_1981_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS(v_binderType_1981_, v_p_u2082_1982_, v_h_1983_, v_a_1987_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_2014_ = _res.v0;
v___y_2015_ = _res.v1;
}
if (v___y_2015_ == 0)
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___y_2019_; uint8_t v___y_2020_; 
v___x_2016_ = lean_unsigned_to_nat(1u);
v___x_2017_ = lean_mk_empty_array_with_capacity(v___x_2016_);
lean_inc_ref(v___x_2017_);
v___x_2018_ = lean_array_push(v___x_2017_, v___y_2014_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateS(v_body_1984_, v___x_2018_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_2019_ = _res.v0;
v___y_2020_ = _res.v1;
}
if (v___y_2020_ == 0)
{
lean_object* v___x_2021_; 
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc_ref(v___y_1991_);
lean_inc(v___y_1990_);
lean_inc_ref(v___y_1989_);
lean_inc(v___y_1988_);
lean_inc(v___y_2019_);
v___x_2021_ = lean_apply_11(v_simpBody_1985_, v___y_2019_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, lean_box(0));
if (lean_ptr_tag(v___x_2021_) == 0)
{
lean_object* v_a_2022_; 
v_a_2022_ = lean_ctor_get(v___x_2021_, 0);
lean_inc(v_a_2022_);
lean_dec_ref_known(v___x_2021_, 1);
if (lean_obj_tag(v_a_2022_) == 0)
{
uint8_t v_contextDependent_2023_; lean_object* v___x_2024_; lean_object* v___y_2025_; uint8_t v___y_2026_; 
v_contextDependent_2023_ = lean_ctor_get_uint8(v_a_2022_, 1);
lean_dec_ref_known(v_a_2022_, 0);
v___x_2024_ = lean_array_push(v___x_2017_, v_a_1987_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkForallFVarsS(v___x_2024_, v___y_2019_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; uint8_t v___x_2029_; lean_object* v___x_2030_; 
v___x_2027_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__2, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__2);
v___x_2028_ = l_Lean_mkApp4(v___x_2027_, v_binderType_1981_, v_p_u2082_1982_, v_h_1983_, v_q_u2081_1986_);
v___x_2029_ = 0;
v___x_2030_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2030_, 0, v___y_2025_);
lean_ctor_set(v___x_2030_, 1, v___x_2028_);
lean_ctor_set_uint8(v___x_2030_, sizeof(void*)*2, v___x_2029_);
lean_ctor_set_uint8(v___x_2030_, sizeof(void*)*2 + 1, v_contextDependent_2023_);
v_a_2009_ = v___x_2030_;
goto v___jp_2008_;
}
else
{
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2003_ = v___y_2025_;
goto v___jp_2002_;
}
}
else
{
lean_object* v_e_x27_2031_; lean_object* v_proof_2032_; uint8_t v_contextDependent_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2052_; 
lean_dec(v___y_2019_);
v_e_x27_2031_ = lean_ctor_get(v_a_2022_, 0);
v_proof_2032_ = lean_ctor_get(v_a_2022_, 1);
v_contextDependent_2033_ = lean_ctor_get_uint8(v_a_2022_, sizeof(void*)*2 + 1);
v_isSharedCheck_2052_ = !lean_is_exclusive(v_a_2022_);
if (v_isSharedCheck_2052_ == 0)
{
v___x_2035_ = v_a_2022_;
v_isShared_2036_ = v_isSharedCheck_2052_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_proof_2032_);
lean_inc(v_e_x27_2031_);
lean_dec(v_a_2022_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2052_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2037_; uint8_t v___x_2038_; uint8_t v___x_2039_; uint8_t v___x_2040_; lean_object* v___y_2041_; uint8_t v___y_2042_; 
v___x_2037_ = lean_array_push(v___x_2017_, v_a_1987_);
v___x_2038_ = 0;
v___x_2039_ = 1;
v___x_2040_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2037_, v_proof_2032_, v___x_2038_, v___x_2039_, v___x_2038_, v___x_2039_, v___x_2040_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_2041_ = _res.v0;
v___y_2042_ = _res.v1;
}
if (v___y_2042_ == 0)
{
lean_object* v___y_2043_; uint8_t v___y_2044_; 
lean_inc_ref(v_e_x27_2031_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2037_, v_e_x27_2031_, v___x_2038_, v___x_2039_, v___x_2038_, v___x_2039_, v___x_2040_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_2043_ = _res.v0;
v___y_2044_ = _res.v1;
}
if (v___y_2044_ == 0)
{
lean_object* v___y_2045_; uint8_t v___y_2046_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkForallFVarsS(v___x_2037_, v_e_x27_2031_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_2045_ = _res.v0;
v___y_2046_ = _res.v1;
}
if (v___y_2046_ == 0)
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2050_; 
v___x_2047_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__5, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__5_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___closed__5);
v___x_2048_ = l_Lean_mkApp6(v___x_2047_, v_binderType_1981_, v_p_u2082_1982_, v_q_u2081_1986_, v___y_2043_, v_h_1983_, v___y_2041_);
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 1, v___x_2048_);
lean_ctor_set(v___x_2035_, 0, v___y_2045_);
v___x_2050_ = v___x_2035_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v___y_2045_);
lean_ctor_set(v_reuseFailAlloc_2051_, 1, v___x_2048_);
lean_ctor_set_uint8(v_reuseFailAlloc_2051_, sizeof(void*)*2 + 1, v_contextDependent_2033_);
v___x_2050_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*2, v___x_2038_);
v_a_2009_ = v___x_2050_;
goto v___jp_2008_;
}
}
else
{
lean_dec(v___y_2043_);
lean_dec(v___y_2041_);
lean_del_object(v___x_2035_);
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2003_ = v___y_2045_;
goto v___jp_2002_;
}
}
else
{
lean_dec(v___y_2041_);
lean_dec_ref(v___x_2037_);
lean_del_object(v___x_2035_);
lean_dec_ref(v_e_x27_2031_);
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2003_ = v___y_2043_;
goto v___jp_2002_;
}
}
else
{
lean_dec_ref(v___x_2037_);
lean_del_object(v___x_2035_);
lean_dec_ref(v_e_x27_2031_);
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2003_ = v___y_2041_;
goto v___jp_2002_;
}
}
}
}
else
{
lean_object* v_a_2053_; 
lean_dec(v___y_2019_);
lean_dec_ref(v___x_2017_);
lean_dec_ref(v_a_1987_);
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2053_ = lean_ctor_get(v___x_2021_, 0);
lean_inc(v_a_2053_);
lean_dec_ref_known(v___x_2021_, 1);
v_a_2003_ = v_a_2053_;
goto v___jp_2002_;
}
}
else
{
lean_dec_ref(v___x_2017_);
lean_dec_ref(v_a_1987_);
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_simpBody_1985_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2003_ = v___y_2019_;
goto v___jp_2002_;
}
}
else
{
lean_dec_ref(v_a_1987_);
lean_dec_ref(v_q_u2081_1986_);
lean_dec_ref(v_simpBody_1985_);
lean_dec_ref(v_body_1984_);
lean_dec_ref(v_h_1983_);
lean_dec_ref(v_p_u2082_1982_);
lean_dec_ref(v_binderType_1981_);
v_a_2003_ = v___y_2014_;
goto v___jp_2002_;
}
v___jp_2002_:
{
lean_object* v___x_2004_; lean_object* v___y_2005_; uint8_t v___y_2006_; uint8_t v_tag_2007_; 
v___x_2004_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0(v___y_1990_, v_transientCache_1999_, v_funext_2001_, v___x_2004_);
v___y_2005_ = _res.v0;
v___y_2006_ = _res.v1;
}
lean_dec(v___y_2005_);
v_tag_2007_ = 1;
struct lean_results_1 _res = {v_a_2003_, v_tag_2007_};
return _res;
}
v___jp_2008_:
{
lean_object* v___x_2010_; lean_object* v___y_2011_; uint8_t v___y_2012_; uint8_t v_tag_2013_; 
lean_inc_ref(v_a_2009_);
v___x_2010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2010_, 0, v_a_2009_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__0(v___y_1990_, v_transientCache_1999_, v_funext_2001_, v___x_2010_);
v___y_2011_ = _res.v0;
v___y_2012_ = _res.v1;
}
lean_dec_ref_known(v___x_2010_, 1);
lean_dec(v___y_2011_);
v_tag_2013_ = 0;
struct lean_results_1 _res = {v_a_2009_, v_tag_2013_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___boxed(lean_object** _args){
lean_object* v_binderType_2054_ = _args[0];
lean_object* v_p_u2082_2055_ = _args[1];
lean_object* v_h_2056_ = _args[2];
lean_object* v_body_2057_ = _args[3];
lean_object* v_simpBody_2058_ = _args[4];
lean_object* v_q_u2081_2059_ = _args[5];
lean_object* v_a_2060_ = _args[6];
lean_object* v___y_2061_ = _args[7];
lean_object* v___y_2062_ = _args[8];
lean_object* v___y_2063_ = _args[9];
lean_object* v___y_2064_ = _args[10];
lean_object* v___y_2065_ = _args[11];
lean_object* v___y_2066_ = _args[12];
lean_object* v___y_2067_ = _args[13];
lean_object* v___y_2068_ = _args[14];
lean_object* v___y_2069_ = _args[15];
lean_object* v___y_2070_ = _args[16];
_start:
{
lean_object* v_res_2071_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1(v_binderType_2054_, v_p_u2082_2055_, v_h_2056_, v_body_2057_, v_simpBody_2058_, v_q_u2081_2059_, v_a_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
v_res_2071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2071_, 0, _res.v0);
}
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec(v___y_2063_);
lean_dec_ref(v___y_2062_);
lean_dec(v___y_2061_);
return v_res_2071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg(lean_object* v_fvarId_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v___x_2075_; 
v___x_2075_ = l_Lean_Expr_fvar___override(v_fvarId_2072_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2075_, v___y_2073_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg___boxed(lean_object* v_fvarId_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_){
_start:
{
lean_object* v_res_2081_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg(v_fvarId_2078_, v___y_2079_);
v_res_2081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2081_, 0, _res.v0);
}
lean_dec(v___y_2079_);
return v_res_2081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___lam__0(lean_object* v_k_2082_, lean_object* v_x_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v___x_2094_; lean_object* v___y_2095_; uint8_t v___y_2096_; 
v___x_2094_ = l_Lean_Expr_fvarId_x21(v_x_2083_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg(v___x_2094_, v___y_2088_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
if (v___y_2096_ == 0)
{
lean_object* v___x_2097_; 
lean_inc(v___y_2092_);
lean_inc_ref(v___y_2091_);
lean_inc(v___y_2090_);
lean_inc_ref(v___y_2089_);
lean_inc(v___y_2088_);
lean_inc_ref(v___y_2087_);
lean_inc(v___y_2086_);
lean_inc_ref(v___y_2085_);
lean_inc(v___y_2084_);
v___x_2097_ = lean_apply_11(v_k_2082_, v___y_2095_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2097_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2097_);
lean_dec_ref(v___x_2097_);
return _res;
}
else
{
uint8_t v_tag_2098_; 
lean_dec_ref(v_k_2082_);
v_tag_2098_ = 1;
struct lean_results_1 _res = {v___y_2095_, v_tag_2098_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___lam__0___boxed(lean_object* v_k_2099_, lean_object* v_x_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v_res_2111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___lam__0(v_k_2099_, v_x_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
v_res_2111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2111_, 0, _res.v0);
}
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
lean_dec(v___y_2107_);
lean_dec_ref(v___y_2106_);
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
lean_dec(v___y_2103_);
lean_dec_ref(v___y_2102_);
lean_dec(v___y_2101_);
lean_dec_ref(v_x_2100_);
return v_res_2111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___lam__0(lean_object* v_k_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v_b_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v___x_2124_; 
lean_inc(v___y_2122_);
lean_inc_ref(v___y_2121_);
lean_inc(v___y_2120_);
lean_inc_ref(v___y_2119_);
lean_inc(v___y_2117_);
lean_inc_ref(v___y_2116_);
lean_inc(v___y_2115_);
lean_inc_ref(v___y_2114_);
lean_inc(v___y_2113_);
v___x_2124_ = lean_apply_11(v_k_2112_, v_b_2118_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2124_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2124_);
lean_dec_ref(v___x_2124_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_k_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v_b_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
lean_object* v_res_2137_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___lam__0(v_k_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v_b_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
lean_dec(v___y_2133_);
lean_dec_ref(v___y_2132_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
return v_res_2137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg(lean_object* v_name_2138_, uint8_t v_bi_2139_, lean_object* v_type_2140_, lean_object* v_k_2141_, uint8_t v_kind_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_){
_start:
{
lean_object* v___f_2153_; lean_object* v___y_2154_; uint8_t v___y_2155_; 
lean_inc(v___y_2147_);
lean_inc_ref(v___y_2146_);
lean_inc(v___y_2145_);
lean_inc_ref(v___y_2144_);
lean_inc(v___y_2143_);
v___f_2153_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_2153_, 0, v_k_2141_);
lean_closure_set(v___f_2153_, 1, v___y_2143_);
lean_closure_set(v___f_2153_, 2, v___y_2144_);
lean_closure_set(v___f_2153_, 3, v___y_2145_);
lean_closure_set(v___f_2153_, 4, v___y_2146_);
lean_closure_set(v___f_2153_, 5, v___y_2147_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_2138_, v_bi_2139_, v_type_2140_, v___f_2153_, v_kind_2142_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
if (v___y_2155_ == 0)
{
struct lean_results_1 _res = {v___y_2154_, v___y_2155_};
return _res;
}
else
{
uint8_t v_tag_2156_; 
v_tag_2156_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2156_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg___boxed(lean_object* v_name_2157_, lean_object* v_bi_2158_, lean_object* v_type_2159_, lean_object* v_k_2160_, lean_object* v_kind_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_){
_start:
{
uint8_t v_bi_boxed_2172_; uint8_t v_kind_boxed_2173_; lean_object* v_res_2174_; 
v_bi_boxed_2172_ = lean_unbox(v_bi_2158_);
v_kind_boxed_2173_ = lean_unbox(v_kind_2161_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg(v_name_2157_, v_bi_boxed_2172_, v_type_2159_, v_k_2160_, v_kind_boxed_2173_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_);
v_res_2174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2174_, 0, _res.v0);
}
lean_dec(v___y_2170_);
lean_dec_ref(v___y_2169_);
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2162_);
return v_res_2174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(lean_object* v_name_2175_, uint8_t v_bi_2176_, lean_object* v_type_2177_, lean_object* v_k_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_){
_start:
{
lean_object* v___f_2189_; uint8_t v___x_2190_; 
v___f_2189_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_2189_, 0, v_k_2178_);
v___x_2190_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg(v_name_2175_, v_bi_2176_, v_type_2177_, v___f_2189_, v___x_2190_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg___boxed(lean_object* v_name_2193_, lean_object* v_bi_2194_, lean_object* v_type_2195_, lean_object* v_k_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
uint8_t v_bi_boxed_2207_; lean_object* v_res_2208_; 
v_bi_boxed_2207_ = lean_unbox(v_bi_2194_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(v_name_2193_, v_bi_boxed_2207_, v_type_2195_, v_k_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
v_res_2208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2208_, 0, _res.v0);
}
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
return v_res_2208_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__3(void){
_start:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2212_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__2));
v___x_2213_ = lean_unsigned_to_nat(37u);
v___x_2214_ = lean_unsigned_to_nat(284u);
v___x_2215_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__1));
v___x_2216_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__0));
v___x_2217_ = l_mkPanicMessageWithDecl(v___x_2216_, v___x_2215_, v___x_2214_, v___x_2213_, v___x_2212_);
return v___x_2217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain(lean_object* v_simpBody_2218_, lean_object* v_e_2219_, lean_object* v_p_u2082_2220_, lean_object* v_h_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_){
_start:
{
if (lean_ptr_tag(v_e_2219_) == 7)
{
lean_object* v_binderName_2232_; lean_object* v_binderType_2233_; lean_object* v_body_2234_; uint8_t v_binderInfo_2235_; lean_object* v_q_u2081_2236_; lean_object* v___f_2237_; 
v_binderName_2232_ = lean_ctor_get(v_e_2219_, 0);
lean_inc_n(v_binderName_2232_, 2);
v_binderType_2233_ = lean_ctor_get(v_e_2219_, 1);
lean_inc_ref_n(v_binderType_2233_, 2);
v_body_2234_ = lean_ctor_get(v_e_2219_, 2);
lean_inc_ref_n(v_body_2234_, 2);
v_binderInfo_2235_ = lean_ctor_get_uint8(v_e_2219_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2219_, 3);
v_q_u2081_2236_ = l_Lean_mkLambda(v_binderName_2232_, v_binderInfo_2235_, v_binderType_2233_, v_body_2234_);
lean_inc_ref(v_p_u2082_2220_);
v___f_2237_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___lam__1___boxed), 17, 6);
lean_closure_set(v___f_2237_, 0, v_binderType_2233_);
lean_closure_set(v___f_2237_, 1, v_p_u2082_2220_);
lean_closure_set(v___f_2237_, 2, v_h_2221_);
lean_closure_set(v___f_2237_, 3, v_body_2234_);
lean_closure_set(v___f_2237_, 4, v_simpBody_2218_);
lean_closure_set(v___f_2237_, 5, v_q_u2081_2236_);
return l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(v_binderName_2232_, v_binderInfo_2235_, v_p_u2082_2220_, v___f_2237_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_);
}
else
{
lean_object* v___x_2240_; 
lean_dec_ref(v_h_2221_);
lean_dec_ref(v_p_u2082_2220_);
lean_dec_ref(v_e_2219_);
lean_dec_ref(v_simpBody_2218_);
v___x_2240_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__3, &l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__3_once, _init_l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___closed__3);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__1(v___x_2240_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain___boxed(lean_object* v_simpBody_2243_, lean_object* v_e_2244_, lean_object* v_p_u2082_2245_, lean_object* v_h_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain(v_simpBody_2243_, v_e_2244_, v_p_u2082_2245_, v_h_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
lean_dec(v_a_2253_);
lean_dec_ref(v_a_2252_);
lean_dec(v_a_2251_);
lean_dec_ref(v_a_2250_);
lean_dec(v_a_2249_);
lean_dec_ref(v_a_2248_);
lean_dec(v_a_2247_);
return v_res_2257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0(lean_object* v_fvarId_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___redArg(v_fvarId_2258_, v___y_2260_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0___boxed(lean_object* v_fvarId_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
lean_object* v_res_2276_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__0(v_fvarId_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_);
v_res_2276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2276_, 0, _res.v0);
}
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
lean_dec(v___y_2272_);
lean_dec_ref(v___y_2271_);
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
return v_res_2276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1(lean_object* v_00_u03b1_2277_, lean_object* v_name_2278_, uint8_t v_bi_2279_, lean_object* v_type_2280_, lean_object* v_k_2281_, uint8_t v_kind_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___redArg(v_name_2278_, v_bi_2279_, v_type_2280_, v_k_2281_, v_kind_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2295_, lean_object* v_name_2296_, lean_object* v_bi_2297_, lean_object* v_type_2298_, lean_object* v_k_2299_, lean_object* v_kind_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
uint8_t v_bi_boxed_2311_; uint8_t v_kind_boxed_2312_; lean_object* v_res_2313_; 
v_bi_boxed_2311_ = lean_unbox(v_bi_2297_);
v_kind_boxed_2312_ = lean_unbox(v_kind_2300_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0_spec__1(v_00_u03b1_2295_, v_name_2296_, v_bi_boxed_2311_, v_type_2298_, v_k_2299_, v_kind_boxed_2312_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v_res_2313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2313_, 0, _res.v0);
}
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
lean_dec_ref(v___y_2306_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
lean_dec(v___y_2301_);
return v_res_2313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0(lean_object* v_00_u03b1_2314_, lean_object* v_name_2315_, uint8_t v_bi_2316_, lean_object* v_type_2317_, lean_object* v_k_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
return l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(v_name_2315_, v_bi_2316_, v_type_2317_, v_k_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___boxed(lean_object* v_00_u03b1_2331_, lean_object* v_name_2332_, lean_object* v_bi_2333_, lean_object* v_type_2334_, lean_object* v_k_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_){
_start:
{
uint8_t v_bi_boxed_2346_; lean_object* v_res_2347_; 
v_bi_boxed_2346_ = lean_unbox(v_bi_2333_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0(v_00_u03b1_2331_, v_name_2332_, v_bi_boxed_2346_, v_type_2334_, v_k_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_);
v_res_2347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2347_, 0, _res.v0);
}
lean_dec(v___y_2344_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
lean_dec(v___y_2338_);
lean_dec_ref(v___y_2337_);
lean_dec(v___y_2336_);
return v_res_2347_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(lean_object* v_xs_2348_, lean_object* v_b_2349_, lean_object* v_r_2350_, uint8_t v_cd_u2080_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_){
_start:
{
uint8_t v___y_2360_; 
if (lean_ptr_tag(v_r_2350_) == 0)
{
lean_dec_ref(v_b_2349_);
lean_dec_ref(v_xs_2348_);
if (v_cd_u2080_2351_ == 0)
{
uint8_t v_contextDependent_2363_; 
v_contextDependent_2363_ = lean_ctor_get_uint8(v_r_2350_, 1);
lean_dec_ref_known(v_r_2350_, 0);
v___y_2360_ = v_contextDependent_2363_;
goto v___jp_2359_;
}
else
{
lean_dec_ref_known(v_r_2350_, 0);
v___y_2360_ = v_cd_u2080_2351_;
goto v___jp_2359_;
}
}
else
{
lean_object* v_e_x27_2364_; lean_object* v_proof_2365_; uint8_t v_done_2366_; uint8_t v_contextDependent_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2405_; 
v_e_x27_2364_ = lean_ctor_get(v_r_2350_, 0);
v_proof_2365_ = lean_ctor_get(v_r_2350_, 1);
v_done_2366_ = lean_ctor_get_uint8(v_r_2350_, sizeof(void*)*2);
v_contextDependent_2367_ = lean_ctor_get_uint8(v_r_2350_, sizeof(void*)*2 + 1);
v_isSharedCheck_2405_ = !lean_is_exclusive(v_r_2350_);
if (v_isSharedCheck_2405_ == 0)
{
v___x_2369_ = v_r_2350_;
v_isShared_2370_ = v_isSharedCheck_2405_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_proof_2365_);
lean_inc(v_e_x27_2364_);
lean_dec(v_r_2350_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2405_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
uint8_t v___y_2372_; lean_object* v___x_2377_; lean_object* v___x_2378_; uint8_t v___x_2379_; uint8_t v___x_2380_; 
v___x_2377_ = lean_array_get_size(v_xs_2348_);
v___x_2378_ = lean_unsigned_to_nat(0u);
v___x_2379_ = lean_nat_dec_eq(v___x_2377_, v___x_2378_);
v___x_2380_ = 1;
if (v___x_2379_ == 0)
{
uint8_t v___x_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; 
lean_del_object(v___x_2369_);
v___x_2381_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2348_, v_proof_2365_, v___x_2379_, v___x_2380_, v___x_2379_, v___x_2380_, v___x_2381_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
if (v___y_2383_ == 0)
{
lean_object* v___y_2384_; uint8_t v___y_2385_; 
lean_inc_ref(v_e_x27_2364_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2348_, v_e_x27_2364_, v___x_2379_, v___x_2380_, v___x_2380_, v___x_2381_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2384_ = _res.v0;
v___y_2385_ = _res.v1;
}
if (v___y_2385_ == 0)
{
lean_object* v___y_2386_; uint8_t v___y_2387_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_2384_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v___y_2387_ == 0)
{
lean_object* v___y_2388_; uint8_t v___y_2389_; 
lean_inc_ref(v_xs_2348_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkForallCongrFor(v_xs_2348_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2388_ = _res.v0;
v___y_2389_ = _res.v1;
}
if (v___y_2389_ == 0)
{
lean_object* v___y_2390_; uint8_t v___y_2391_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2348_, v_b_2349_, v___x_2379_, v___x_2380_, v___x_2379_, v___x_2380_, v___x_2381_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
if (v___y_2391_ == 0)
{
lean_object* v___y_2392_; uint8_t v___y_2393_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2348_, v_e_x27_2364_, v___x_2379_, v___x_2380_, v___x_2379_, v___x_2380_, v___x_2381_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_);
v___y_2392_ = _res.v0;
v___y_2393_ = _res.v1;
}
lean_dec_ref(v_xs_2348_);
if (v___y_2393_ == 0)
{
lean_object* v___x_2394_; uint8_t v___y_2396_; 
v___x_2394_ = l_Lean_mkApp3(v___y_2388_, v___y_2390_, v___y_2392_, v___y_2382_);
if (v_cd_u2080_2351_ == 0)
{
v___y_2396_ = v_contextDependent_2367_;
goto v___jp_2395_;
}
else
{
v___y_2396_ = v___x_2380_;
goto v___jp_2395_;
}
v___jp_2395_:
{
lean_object* v___x_2397_; uint8_t v_tag_2398_; 
v___x_2397_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2397_, 0, v___y_2386_);
lean_ctor_set(v___x_2397_, 1, v___x_2394_);
lean_ctor_set_uint8(v___x_2397_, sizeof(void*)*2, v___x_2379_);
lean_ctor_set_uint8(v___x_2397_, sizeof(void*)*2 + 1, v___y_2396_);
v_tag_2398_ = 0;
struct lean_results_1 _res = {v___x_2397_, v_tag_2398_};
return _res;
}
}
else
{
uint8_t v_tag_2399_; 
lean_dec(v___y_2390_);
lean_dec(v___y_2388_);
lean_dec(v___y_2386_);
lean_dec(v___y_2382_);
v_tag_2399_ = 1;
struct lean_results_1 _res = {v___y_2392_, v_tag_2399_};
return _res;
}
}
else
{
uint8_t v_tag_2400_; 
lean_dec(v___y_2388_);
lean_dec(v___y_2386_);
lean_dec(v___y_2382_);
lean_dec_ref(v_e_x27_2364_);
lean_dec_ref(v_xs_2348_);
v_tag_2400_ = 1;
struct lean_results_1 _res = {v___y_2390_, v_tag_2400_};
return _res;
}
}
else
{
uint8_t v_tag_2401_; 
lean_dec(v___y_2386_);
lean_dec(v___y_2382_);
lean_dec_ref(v_e_x27_2364_);
lean_dec_ref(v_b_2349_);
lean_dec_ref(v_xs_2348_);
v_tag_2401_ = 1;
struct lean_results_1 _res = {v___y_2388_, v_tag_2401_};
return _res;
}
}
else
{
uint8_t v_tag_2402_; 
lean_dec(v___y_2382_);
lean_dec_ref(v_e_x27_2364_);
lean_dec_ref(v_b_2349_);
lean_dec_ref(v_xs_2348_);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___y_2386_, v_tag_2402_};
return _res;
}
}
else
{
uint8_t v_tag_2403_; 
lean_dec(v___y_2382_);
lean_dec_ref(v_e_x27_2364_);
lean_dec_ref(v_b_2349_);
lean_dec_ref(v_xs_2348_);
v_tag_2403_ = 1;
struct lean_results_1 _res = {v___y_2384_, v_tag_2403_};
return _res;
}
}
else
{
uint8_t v_tag_2404_; 
lean_dec_ref(v_e_x27_2364_);
lean_dec_ref(v_b_2349_);
lean_dec_ref(v_xs_2348_);
v_tag_2404_ = 1;
struct lean_results_1 _res = {v___y_2382_, v_tag_2404_};
return _res;
}
}
else
{
lean_dec_ref(v_b_2349_);
lean_dec_ref(v_xs_2348_);
if (v_cd_u2080_2351_ == 0)
{
v___y_2372_ = v_contextDependent_2367_;
goto v___jp_2371_;
}
else
{
v___y_2372_ = v___x_2380_;
goto v___jp_2371_;
}
}
v___jp_2371_:
{
lean_object* v___x_2374_; 
if (v_isShared_2370_ == 0)
{
v___x_2374_ = v___x_2369_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2376_; 
v_reuseFailAlloc_2376_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2376_, 0, v_e_x27_2364_);
lean_ctor_set(v_reuseFailAlloc_2376_, 1, v_proof_2365_);
lean_ctor_set_uint8(v_reuseFailAlloc_2376_, sizeof(void*)*2, v_done_2366_);
v___x_2374_ = v_reuseFailAlloc_2376_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
uint8_t v_tag_2375_; 
lean_ctor_set_uint8(v___x_2374_, sizeof(void*)*2 + 1, v___y_2372_);
v_tag_2375_ = 0;
struct lean_results_1 _res = {v___x_2374_, v_tag_2375_};
return _res;
}
}
}
}
v___jp_2359_:
{
lean_object* v___x_2361_; uint8_t v_tag_2362_; 
v___x_2361_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_2360_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg___boxed(lean_object* v_xs_2406_, lean_object* v_b_2407_, lean_object* v_r_2408_, lean_object* v_cd_u2080_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_){
_start:
{
uint8_t v_cd_u2080_boxed_2417_; lean_object* v_res_2418_; 
v_cd_u2080_boxed_2417_ = lean_unbox(v_cd_u2080_2409_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(v_xs_2406_, v_b_2407_, v_r_2408_, v_cd_u2080_boxed_2417_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_);
v_res_2418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2418_, 0, _res.v0);
}
lean_dec(v_a_2415_);
lean_dec_ref(v_a_2414_);
lean_dec(v_a_2413_);
lean_dec_ref(v_a_2412_);
lean_dec(v_a_2411_);
lean_dec_ref(v_a_2410_);
return v_res_2418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr(lean_object* v_xs_2419_, lean_object* v_b_2420_, lean_object* v_r_2421_, uint8_t v_cd_u2080_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(v_xs_2419_, v_b_2420_, v_r_2421_, v_cd_u2080_2422_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___boxed(lean_object* v_xs_2435_, lean_object* v_b_2436_, lean_object* v_r_2437_, lean_object* v_cd_u2080_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_){
_start:
{
uint8_t v_cd_u2080_boxed_2449_; lean_object* v_res_2450_; 
v_cd_u2080_boxed_2449_ = lean_unbox(v_cd_u2080_2438_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr(v_xs_2435_, v_b_2436_, v_r_2437_, v_cd_u2080_boxed_2449_, v_a_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_);
v_res_2450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2450_, 0, _res.v0);
}
lean_dec(v_a_2447_);
lean_dec_ref(v_a_2446_);
lean_dec(v_a_2445_);
lean_dec_ref(v_a_2444_);
lean_dec(v_a_2443_);
lean_dec_ref(v_a_2442_);
lean_dec(v_a_2441_);
lean_dec_ref(v_a_2440_);
lean_dec(v_a_2439_);
return v_res_2450_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0(lean_object* v_a_2451_, lean_object* v_transientCache_2452_, lean_object* v_funext_2453_, lean_object* v_a_x3f_2454_){
_start:
{
lean_object* v___x_2456_; lean_object* v_numSteps_2457_; lean_object* v_persistentCache_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2468_; 
v___x_2456_ = lean_st_ref_take(v_a_2451_);
v_numSteps_2457_ = lean_ctor_get(v___x_2456_, 0);
v_persistentCache_2458_ = lean_ctor_get(v___x_2456_, 1);
v_isSharedCheck_2468_ = !lean_is_exclusive(v___x_2456_);
if (v_isSharedCheck_2468_ == 0)
{
lean_object* v_unused_2469_; lean_object* v_unused_2470_; 
v_unused_2469_ = lean_ctor_get(v___x_2456_, 3);
lean_dec(v_unused_2469_);
v_unused_2470_ = lean_ctor_get(v___x_2456_, 2);
lean_dec(v_unused_2470_);
v___x_2460_ = v___x_2456_;
v_isShared_2461_ = v_isSharedCheck_2468_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_persistentCache_2458_);
lean_inc(v_numSteps_2457_);
lean_dec(v___x_2456_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2468_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2462_; lean_object* v___x_2464_; 
v___x_2462_ = lean_box(0);
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 3, v_funext_2453_);
lean_ctor_set(v___x_2460_, 2, v_transientCache_2452_);
v___x_2464_ = v___x_2460_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_numSteps_2457_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v_persistentCache_2458_);
lean_ctor_set(v_reuseFailAlloc_2467_, 2, v_transientCache_2452_);
lean_ctor_set(v_reuseFailAlloc_2467_, 3, v_funext_2453_);
v___x_2464_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
lean_object* v___x_2465_; uint8_t v_tag_2466_; 
v___x_2465_ = lean_st_ref_put(v_a_2451_, v___x_2464_);
v_tag_2466_ = 0;
struct lean_results_1 _res = {v___x_2462_, v_tag_2466_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0___boxed(lean_object* v_a_2471_, lean_object* v_transientCache_2472_, lean_object* v_funext_2473_, lean_object* v_a_x3f_2474_, lean_object* v___y_2475_){
_start:
{
lean_object* v_res_2476_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0(v_a_2471_, v_transientCache_2472_, v_funext_2473_, v_a_x3f_2474_);
v_res_2476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2476_, 0, _res.v0);
}
lean_dec(v_a_x3f_2474_);
lean_dec(v_a_2471_);
return v_res_2476_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg(lean_object* v_xs_2477_, lean_object* v_k_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_){
_start:
{
lean_object* v___x_2489_; lean_object* v___x_2490_; uint8_t v___x_2491_; 
v___x_2489_ = lean_array_get_size(v_xs_2477_);
v___x_2490_ = lean_unsigned_to_nat(0u);
v___x_2491_ = lean_nat_dec_eq(v___x_2489_, v___x_2490_);
if (v___x_2491_ == 0)
{
lean_object* v___x_2492_; lean_object* v_transientCache_2493_; lean_object* v___x_2494_; lean_object* v_funext_2495_; lean_object* v_r_2496_; 
v___x_2492_ = lean_st_ref_get(v_a_2481_);
v_transientCache_2493_ = lean_ctor_get(v___x_2492_, 2);
lean_inc_ref(v_transientCache_2493_);
lean_dec(v___x_2492_);
v___x_2494_ = lean_st_ref_get(v_a_2481_);
v_funext_2495_ = lean_ctor_get(v___x_2494_, 3);
lean_inc_ref(v_funext_2495_);
lean_dec(v___x_2494_);
lean_inc(v_a_2487_);
lean_inc_ref(v_a_2486_);
lean_inc(v_a_2485_);
lean_inc_ref(v_a_2484_);
lean_inc(v_a_2483_);
lean_inc_ref(v_a_2482_);
lean_inc(v_a_2481_);
lean_inc_ref(v_a_2480_);
lean_inc(v_a_2479_);
v_r_2496_ = lean_apply_10(v_k_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, lean_box(0));
if (lean_ptr_tag(v_r_2496_) == 0)
{
lean_object* v_a_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2507_; 
v_a_2497_ = lean_ctor_get(v_r_2496_, 0);
v_isSharedCheck_2507_ = !lean_is_exclusive(v_r_2496_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2499_ = v_r_2496_;
v_isShared_2500_ = v_isSharedCheck_2507_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_a_2497_);
lean_dec(v_r_2496_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2507_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2502_; 
lean_inc(v_a_2497_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set_tag(v___x_2499_, 1);
v___x_2502_ = v___x_2499_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v_a_2497_);
v___x_2502_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
lean_object* v___y_2503_; uint8_t v___y_2504_; uint8_t v_tag_2505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0(v_a_2481_, v_transientCache_2493_, v_funext_2495_, v___x_2502_);
v___y_2503_ = _res.v0;
v___y_2504_ = _res.v1;
}
lean_dec_ref(v___x_2502_);
lean_dec(v___y_2503_);
v_tag_2505_ = 0;
struct lean_results_1 _res = {v_a_2497_, v_tag_2505_};
return _res;
}
}
}
else
{
lean_object* v_a_2508_; lean_object* v___x_2509_; lean_object* v___y_2510_; uint8_t v___y_2511_; uint8_t v_tag_2512_; 
v_a_2508_ = lean_ctor_get(v_r_2496_, 0);
lean_inc(v_a_2508_);
lean_dec_ref_known(v_r_2496_, 1);
v___x_2509_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___lam__0(v_a_2481_, v_transientCache_2493_, v_funext_2495_, v___x_2509_);
v___y_2510_ = _res.v0;
v___y_2511_ = _res.v1;
}
lean_dec(v___y_2510_);
v_tag_2512_ = 1;
struct lean_results_1 _res = {v_a_2508_, v_tag_2512_};
return _res;
}
}
else
{
lean_object* v___x_2513_; 
lean_inc(v_a_2487_);
lean_inc_ref(v_a_2486_);
lean_inc(v_a_2485_);
lean_inc_ref(v_a_2484_);
lean_inc(v_a_2483_);
lean_inc_ref(v_a_2482_);
lean_inc(v_a_2481_);
lean_inc_ref(v_a_2480_);
lean_inc(v_a_2479_);
v___x_2513_ = lean_apply_10(v_k_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2513_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2513_);
lean_dec_ref(v___x_2513_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg___boxed(lean_object* v_xs_2514_, lean_object* v_k_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_){
_start:
{
lean_object* v_res_2526_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg(v_xs_2514_, v_k_2515_, v_a_2516_, v_a_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_, v_a_2522_, v_a_2523_, v_a_2524_);
v_res_2526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2526_, 0, _res.v0);
}
lean_dec(v_a_2524_);
lean_dec_ref(v_a_2523_);
lean_dec(v_a_2522_);
lean_dec_ref(v_a_2521_);
lean_dec(v_a_2520_);
lean_dec_ref(v_a_2519_);
lean_dec(v_a_2518_);
lean_dec_ref(v_a_2517_);
lean_dec(v_a_2516_);
lean_dec_ref(v_xs_2514_);
return v_res_2526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under(lean_object* v_00_u03b1_2527_, lean_object* v_xs_2528_, lean_object* v_k_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg(v_xs_2528_, v_k_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___boxed(lean_object* v_00_u03b1_2542_, lean_object* v_xs_2543_, lean_object* v_k_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_){
_start:
{
lean_object* v_res_2555_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under(v_00_u03b1_2542_, v_xs_2543_, v_k_2544_, v_a_2545_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_);
v_res_2555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2555_, 0, _res.v0);
}
lean_dec(v_a_2553_);
lean_dec_ref(v_a_2552_);
lean_dec(v_a_2551_);
lean_dec_ref(v_a_2550_);
lean_dec(v_a_2549_);
lean_dec_ref(v_a_2548_);
lean_dec(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec(v_a_2545_);
lean_dec_ref(v_xs_2543_);
return v_res_2555_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(lean_object* v_xs_2556_, lean_object* v_e_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_){
_start:
{
lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2565_ = lean_unsigned_to_nat(0u);
v___x_2566_ = lean_array_get_size(v_xs_2556_);
return l_Lean_Meta_Sym_instantiateRevRangeS(v_e_2557_, v___x_2565_, v___x_2566_, v_xs_2556_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg___boxed(lean_object* v_xs_2569_, lean_object* v_e_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_){
_start:
{
lean_object* v_res_2578_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(v_xs_2569_, v_e_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v_res_2578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2578_, 0, _res.v0);
}
lean_dec(v_a_2576_);
lean_dec_ref(v_a_2575_);
lean_dec(v_a_2574_);
lean_dec_ref(v_a_2573_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
return v_res_2578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close(lean_object* v_xs_2579_, lean_object* v_e_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(v_xs_2579_, v_e_2580_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___boxed(lean_object* v_xs_2593_, lean_object* v_e_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_){
_start:
{
lean_object* v_res_2605_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close(v_xs_2593_, v_e_2594_, v_a_2595_, v_a_2596_, v_a_2597_, v_a_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_, v_a_2603_);
v_res_2605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2605_, 0, _res.v0);
}
lean_dec(v_a_2603_);
lean_dec_ref(v_a_2602_);
lean_dec(v_a_2601_);
lean_dec_ref(v_a_2600_);
lean_dec(v_a_2599_);
lean_dec_ref(v_a_2598_);
lean_dec(v_a_2597_);
lean_dec_ref(v_a_2596_);
lean_dec(v_a_2595_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___lam__0___boxed(lean_object* v_xs_2606_, lean_object* v_simpBody_2607_, lean_object* v_body_2608_, lean_object* v_cd_2609_, lean_object* v_x_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
uint8_t v_cd_boxed_2621_; lean_object* v_res_2622_; 
v_cd_boxed_2621_ = lean_unbox(v_cd_2609_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___lam__0(v_xs_2606_, v_simpBody_2607_, v_body_2608_, v_cd_boxed_2621_, v_x_2610_, v___y_2611_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_);
v_res_2622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2622_, 0, _res.v0);
}
lean_dec(v___y_2619_);
lean_dec_ref(v___y_2618_);
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec(v___y_2613_);
lean_dec_ref(v___y_2612_);
lean_dec(v___y_2611_);
return v_res_2622_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go(lean_object* v_simpBody_2623_, lean_object* v_xs_2624_, lean_object* v_e_2625_, uint8_t v_cd_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_){
_start:
{
lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; 
if (lean_ptr_tag(v_e_2625_) == 7)
{
lean_object* v_binderName_2655_; lean_object* v_binderType_2656_; lean_object* v_body_2657_; uint8_t v_binderInfo_2658_; lean_object* v___x_2659_; uint8_t v___x_2660_; 
v_binderName_2655_ = lean_ctor_get(v_e_2625_, 0);
v_binderType_2656_ = lean_ctor_get(v_e_2625_, 1);
v_body_2657_ = lean_ctor_get(v_e_2625_, 2);
v_binderInfo_2658_ = lean_ctor_get_uint8(v_e_2625_, sizeof(void*)*3 + 8);
v___x_2659_ = lean_unsigned_to_nat(0u);
v___x_2660_ = lean_expr_has_loose_bvar(v_body_2657_, v___x_2659_);
if (v___x_2660_ == 0)
{
v___y_2638_ = v_a_2627_;
v___y_2639_ = v_a_2628_;
v___y_2640_ = v_a_2629_;
v___y_2641_ = v_a_2630_;
v___y_2642_ = v_a_2631_;
v___y_2643_ = v_a_2632_;
v___y_2644_ = v_a_2633_;
v___y_2645_ = v_a_2634_;
v___y_2646_ = v_a_2635_;
goto v___jp_2637_;
}
else
{
lean_object* v___y_2661_; uint8_t v___y_2662_; 
lean_inc_ref(v_binderType_2656_);
lean_inc_ref(v_xs_2624_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(v_xs_2624_, v_binderType_2656_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
v___y_2661_ = _res.v0;
v___y_2662_ = _res.v1;
}
if (v___y_2662_ == 0)
{
uint8_t v_cd_2664_; lean_object* v___y_2665_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2678_; uint8_t v___y_2679_; 
lean_inc(v___y_2661_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_2661_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
uint8_t v___x_2680_; 
v___x_2680_ = lean_unbox(v___y_2678_);
lean_dec(v___y_2678_);
if (v___x_2680_ == 0)
{
lean_inc_ref(v_body_2657_);
lean_inc(v_binderName_2655_);
lean_dec_ref_known(v_e_2625_, 3);
v_cd_2664_ = v_cd_2626_;
v___y_2665_ = v_a_2627_;
v___y_2666_ = v_a_2628_;
v___y_2667_ = v_a_2629_;
v___y_2668_ = v_a_2630_;
v___y_2669_ = v_a_2631_;
v___y_2670_ = v_a_2632_;
v___y_2671_ = v_a_2633_;
v___y_2672_ = v_a_2634_;
v___y_2673_ = v_a_2635_;
goto v___jp_2663_;
}
else
{
lean_object* v___x_2681_; lean_object* v___y_2682_; uint8_t v___y_2683_; 
lean_inc(v___y_2661_);
v___x_2681_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_2681_, 0, v___y_2661_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg(v_xs_2624_, v___x_2681_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
if (v___y_2683_ == 0)
{
if (lean_obj_tag(v___y_2682_) == 0)
{
lean_inc_ref(v_body_2657_);
lean_inc(v_binderName_2655_);
lean_dec_ref_known(v_e_2625_, 3);
if (v_cd_2626_ == 0)
{
uint8_t v_contextDependent_2684_; 
v_contextDependent_2684_ = lean_ctor_get_uint8(v___y_2682_, 1);
lean_dec_ref_known(v___y_2682_, 0);
v_cd_2664_ = v_contextDependent_2684_;
v___y_2665_ = v_a_2627_;
v___y_2666_ = v_a_2628_;
v___y_2667_ = v_a_2629_;
v___y_2668_ = v_a_2630_;
v___y_2669_ = v_a_2631_;
v___y_2670_ = v_a_2632_;
v___y_2671_ = v_a_2633_;
v___y_2672_ = v_a_2634_;
v___y_2673_ = v_a_2635_;
goto v___jp_2663_;
}
else
{
lean_dec_ref_known(v___y_2682_, 0);
v_cd_2664_ = v___x_2660_;
v___y_2665_ = v_a_2627_;
v___y_2666_ = v_a_2628_;
v___y_2667_ = v_a_2629_;
v___y_2668_ = v_a_2630_;
v___y_2669_ = v_a_2631_;
v___y_2670_ = v_a_2632_;
v___y_2671_ = v_a_2633_;
v___y_2672_ = v_a_2634_;
v___y_2673_ = v_a_2635_;
goto v___jp_2663_;
}
}
else
{
lean_object* v_e_x27_2685_; lean_object* v_proof_2686_; uint8_t v_contextDependent_2687_; lean_object* v___y_2688_; uint8_t v___y_2689_; 
lean_dec(v___y_2661_);
v_e_x27_2685_ = lean_ctor_get(v___y_2682_, 0);
lean_inc_ref(v_e_x27_2685_);
v_proof_2686_ = lean_ctor_get(v___y_2682_, 1);
lean_inc_ref(v_proof_2686_);
v_contextDependent_2687_ = lean_ctor_get_uint8(v___y_2682_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_2682_, 2);
lean_inc_ref(v_xs_2624_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(v_xs_2624_, v_e_2625_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
v___y_2688_ = _res.v0;
v___y_2689_ = _res.v1;
}
if (v___y_2689_ == 0)
{
lean_object* v___y_2690_; uint8_t v___y_2691_; 
lean_inc(v___y_2688_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain(v_simpBody_2623_, v___y_2688_, v_e_x27_2685_, v_proof_2686_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
v___y_2690_ = _res.v0;
v___y_2691_ = _res.v1;
}
if (v___y_2691_ == 0)
{
if (v_cd_2626_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(v_xs_2624_, v___y_2688_, v___y_2690_, v_contextDependent_2687_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
}
else
{
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(v_xs_2624_, v___y_2688_, v___y_2690_, v___x_2660_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
}
}
else
{
lean_dec(v___y_2688_);
lean_dec_ref(v_xs_2624_);
struct lean_results_1 _res = {v___y_2690_, v___y_2691_};
return _res;
}
}
else
{
uint8_t v_tag_2696_; 
lean_dec_ref(v_proof_2686_);
lean_dec_ref(v_e_x27_2685_);
lean_dec_ref(v_xs_2624_);
lean_dec_ref(v_simpBody_2623_);
v_tag_2696_ = 1;
struct lean_results_1 _res = {v___y_2688_, v_tag_2696_};
return _res;
}
}
}
else
{
lean_dec(v___y_2661_);
lean_dec_ref_known(v_e_2625_, 3);
lean_dec_ref(v_xs_2624_);
lean_dec_ref(v_simpBody_2623_);
struct lean_results_1 _res = {v___y_2682_, v___y_2683_};
return _res;
}
}
}
else
{
uint8_t v_tag_2697_; 
lean_dec(v___y_2661_);
lean_dec_ref_known(v_e_2625_, 3);
lean_dec_ref(v_xs_2624_);
lean_dec_ref(v_simpBody_2623_);
v_tag_2697_ = 1;
struct lean_results_1 _res = {v___y_2678_, v_tag_2697_};
return _res;
}
v___jp_2663_:
{
lean_object* v___x_2674_; lean_object* v___f_2675_; 
v___x_2674_ = lean_box(v_cd_2664_);
v___f_2675_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___lam__0___boxed), 15, 4);
lean_closure_set(v___f_2675_, 0, v_xs_2624_);
lean_closure_set(v___f_2675_, 1, v_simpBody_2623_);
lean_closure_set(v___f_2675_, 2, v_body_2657_);
lean_closure_set(v___f_2675_, 3, v___x_2674_);
return l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(v_binderName_2655_, v_binderInfo_2658_, v___y_2661_, v___f_2675_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
}
else
{
uint8_t v_tag_2698_; 
lean_dec_ref_known(v_e_2625_, 3);
lean_dec_ref(v_xs_2624_);
lean_dec_ref(v_simpBody_2623_);
v_tag_2698_ = 1;
struct lean_results_1 _res = {v___y_2661_, v_tag_2698_};
return _res;
}
}
}
else
{
v___y_2638_ = v_a_2627_;
v___y_2639_ = v_a_2628_;
v___y_2640_ = v_a_2629_;
v___y_2641_ = v_a_2630_;
v___y_2642_ = v_a_2631_;
v___y_2643_ = v_a_2632_;
v___y_2644_ = v_a_2633_;
v___y_2645_ = v_a_2634_;
v___y_2646_ = v_a_2635_;
goto v___jp_2637_;
}
v___jp_2637_:
{
lean_object* v___y_2647_; uint8_t v___y_2648_; 
lean_inc_ref(v_xs_2624_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_close___redArg(v_xs_2624_, v_e_2625_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_);
v___y_2647_ = _res.v0;
v___y_2648_ = _res.v1;
}
if (v___y_2648_ == 0)
{
lean_object* v___x_2649_; lean_object* v___y_2650_; uint8_t v___y_2651_; 
lean_inc(v___y_2647_);
v___x_2649_ = lean_apply_1(v_simpBody_2623_, v___y_2647_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_under___redArg(v_xs_2624_, v___x_2649_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_);
v___y_2650_ = _res.v0;
v___y_2651_ = _res.v1;
}
if (v___y_2651_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_mkCongr___redArg(v_xs_2624_, v___y_2647_, v___y_2650_, v_cd_2626_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_);
}
else
{
lean_dec(v___y_2647_);
lean_dec_ref(v_xs_2624_);
struct lean_results_1 _res = {v___y_2650_, v___y_2651_};
return _res;
}
}
else
{
uint8_t v_tag_2654_; 
lean_dec_ref(v_xs_2624_);
lean_dec_ref(v_simpBody_2623_);
v_tag_2654_ = 1;
struct lean_results_1 _res = {v___y_2647_, v_tag_2654_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___lam__0(lean_object* v_xs_2699_, lean_object* v_simpBody_2700_, lean_object* v_body_2701_, uint8_t v_cd_2702_, lean_object* v_x_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_){
_start:
{
lean_object* v___x_2714_; 
v___x_2714_ = lean_array_push(v_xs_2699_, v_x_2703_);
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go(v_simpBody_2700_, v___x_2714_, v_body_2701_, v_cd_2702_, v___y_2704_, v___y_2705_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go___boxed(lean_object* v_simpBody_2717_, lean_object* v_xs_2718_, lean_object* v_e_2719_, lean_object* v_cd_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_){
_start:
{
uint8_t v_cd_boxed_2731_; lean_object* v_res_2732_; 
v_cd_boxed_2731_ = lean_unbox(v_cd_2720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go(v_simpBody_2717_, v_xs_2718_, v_e_2719_, v_cd_boxed_2731_, v_a_2721_, v_a_2722_, v_a_2723_, v_a_2724_, v_a_2725_, v_a_2726_, v_a_2727_, v_a_2728_, v_a_2729_);
v_res_2732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2732_, 0, _res.v0);
}
lean_dec(v_a_2729_);
lean_dec_ref(v_a_2728_);
lean_dec(v_a_2727_);
lean_dec_ref(v_a_2726_);
lean_dec(v_a_2725_);
lean_dec_ref(v_a_2724_);
lean_dec(v_a_2723_);
lean_dec_ref(v_a_2722_);
lean_dec(v_a_2721_);
return v_res_2732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpForall_x27(lean_object* v_simpArrow_2735_, lean_object* v_simpBody_2736_, lean_object* v_e_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_){
_start:
{
uint8_t v___x_2748_; 
v___x_2748_ = l_Lean_Expr_isArrow(v_e_2737_);
if (v___x_2748_ == 0)
{
lean_object* v___y_2749_; uint8_t v___y_2750_; 
lean_dec_ref(v_simpArrow_2735_);
lean_inc_ref(v_e_2737_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_e_2737_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_);
v___y_2749_ = _res.v0;
v___y_2750_ = _res.v1;
}
if (v___y_2750_ == 0)
{
uint8_t v___x_2751_; 
v___x_2751_ = lean_unbox(v___y_2749_);
if (v___x_2751_ == 0)
{
lean_object* v___x_2752_; uint8_t v___x_2753_; uint8_t v___x_2754_; uint8_t v_tag_2755_; 
lean_dec_ref(v_e_2737_);
lean_dec_ref(v_simpBody_2736_);
v___x_2752_ = lean_alloc_ctor(0, 0, 2);
v___x_2753_ = lean_unbox(v___y_2749_);
lean_ctor_set_uint8(v___x_2752_, 0, v___x_2753_);
v___x_2754_ = lean_unbox(v___y_2749_);
lean_dec(v___y_2749_);
lean_ctor_set_uint8(v___x_2752_, 1, v___x_2754_);
v_tag_2755_ = 0;
struct lean_results_1 _res = {v___x_2752_, v_tag_2755_};
return _res;
}
else
{
lean_object* v___x_2756_; 
lean_dec(v___y_2749_);
v___x_2756_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpForall_x27___closed__0));
return l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_go(v_simpBody_2736_, v___x_2756_, v_e_2737_, v___x_2748_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_);
}
}
else
{
uint8_t v_tag_2759_; 
lean_dec_ref(v_e_2737_);
lean_dec_ref(v_simpBody_2736_);
v_tag_2759_ = 1;
struct lean_results_1 _res = {v___y_2749_, v_tag_2759_};
return _res;
}
}
else
{
lean_object* v___x_2760_; 
lean_dec_ref(v_simpBody_2736_);
lean_inc(v_a_2746_);
lean_inc_ref(v_a_2745_);
lean_inc(v_a_2744_);
lean_inc_ref(v_a_2743_);
lean_inc(v_a_2742_);
lean_inc_ref(v_a_2741_);
lean_inc(v_a_2740_);
lean_inc_ref(v_a_2739_);
lean_inc(v_a_2738_);
v___x_2760_ = lean_apply_11(v_simpArrow_2735_, v_e_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2760_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2760_);
lean_dec_ref(v___x_2760_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpForall_x27___boxed(lean_object* v_simpArrow_2761_, lean_object* v_simpBody_2762_, lean_object* v_e_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_){
_start:
{
lean_object* v_res_2774_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpForall_x27(v_simpArrow_2761_, v_simpBody_2762_, v_e_2763_, v_a_2764_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_);
v_res_2774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2774_, 0, _res.v0);
}
lean_dec(v_a_2772_);
lean_dec_ref(v_a_2771_);
lean_dec(v_a_2770_);
lean_dec_ref(v_a_2769_);
lean_dec(v_a_2768_);
lean_dec_ref(v_a_2767_);
lean_dec(v_a_2766_);
lean_dec_ref(v_a_2765_);
lean_dec(v_a_2764_);
return v_res_2774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpExistsPropDomain___lam__0(lean_object* v_binderType_2775_, lean_object* v_e_x27_2776_, lean_object* v_proof_2777_, lean_object* v_body_2778_, lean_object* v_a_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v___y_2790_; uint8_t v___y_2791_; 
lean_inc_ref(v_a_2779_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_mkPropDomainCastS(v_binderType_2775_, v_e_x27_2776_, v_proof_2777_, v_a_2779_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
v___y_2790_ = _res.v0;
v___y_2791_ = _res.v1;
}
if (v___y_2791_ == 0)
{
lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___y_2795_; uint8_t v___y_2796_; 
v___x_2792_ = lean_unsigned_to_nat(1u);
v___x_2793_ = lean_mk_empty_array_with_capacity(v___x_2792_);
lean_inc_ref(v___x_2793_);
v___x_2794_ = lean_array_push(v___x_2793_, v___y_2790_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateS(v_body_2778_, v___x_2794_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
v___y_2795_ = _res.v0;
v___y_2796_ = _res.v1;
}
if (v___y_2796_ == 0)
{
lean_object* v___x_2797_; 
v___x_2797_ = lean_array_push(v___x_2793_, v_a_2779_);
return l_Lean_Meta_Sym_mkLambdaFVarsS(v___x_2797_, v___y_2795_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
}
else
{
lean_dec_ref(v___x_2793_);
lean_dec_ref(v_a_2779_);
struct lean_results_1 _res = {v___y_2795_, v___y_2796_};
return _res;
}
}
else
{
lean_dec_ref(v_a_2779_);
lean_dec_ref(v_body_2778_);
struct lean_results_1 _res = {v___y_2790_, v___y_2791_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___lam__0___boxed(lean_object* v_binderType_2800_, lean_object* v_e_x27_2801_, lean_object* v_proof_2802_, lean_object* v_body_2803_, lean_object* v_a_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v_res_2815_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpExistsPropDomain___lam__0(v_binderType_2800_, v_e_x27_2801_, v_proof_2802_, v_body_2803_, v_a_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_);
v_res_2815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2815_, 0, _res.v0);
}
lean_dec(v___y_2813_);
lean_dec_ref(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec_ref(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
return v_res_2815_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__5(void){
_start:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2824_ = lean_box(0);
v___x_2825_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__4));
v___x_2826_ = l_Lean_mkConst(v___x_2825_, v___x_2824_);
return v___x_2826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpExistsPropDomain(lean_object* v_e_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_){
_start:
{
lean_object* v___x_2841_; uint8_t v___x_2842_; 
v___x_2841_ = l_Lean_Expr_cleanupAnnotations(v_e_2827_);
v___x_2842_ = l_Lean_Expr_isApp(v___x_2841_);
if (v___x_2842_ == 0)
{
lean_dec_ref(v___x_2841_);
goto v___jp_2838_;
}
else
{
lean_object* v___x_2843_; uint8_t v___x_2844_; 
v___x_2843_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2841_);
v___x_2844_ = l_Lean_Expr_isApp(v___x_2843_);
if (v___x_2844_ == 0)
{
lean_dec_ref(v___x_2843_);
lean_dec_ref(v___x_2841_);
goto v___jp_2838_;
}
else
{
lean_object* v___x_2845_; lean_object* v___x_2846_; uint8_t v___x_2847_; 
v___x_2845_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2843_);
lean_dec_ref(v___x_2843_);
v___x_2846_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__2));
v___x_2847_ = l_Lean_Expr_isConstOf(v___x_2845_, v___x_2846_);
if (v___x_2847_ == 0)
{
lean_dec_ref(v___x_2845_);
lean_dec_ref(v___x_2841_);
goto v___jp_2838_;
}
else
{
lean_object* v_arg_2848_; 
v_arg_2848_ = lean_ctor_get(v___x_2841_, 1);
lean_inc_ref(v_arg_2848_);
lean_dec_ref(v___x_2841_);
if (lean_ptr_tag(v_arg_2848_) == 6)
{
lean_object* v_binderName_2849_; lean_object* v_binderType_2850_; lean_object* v_body_2851_; uint8_t v_binderInfo_2852_; lean_object* v___y_2853_; uint8_t v___y_2854_; 
v_binderName_2849_ = lean_ctor_get(v_arg_2848_, 0);
v_binderType_2850_ = lean_ctor_get(v_arg_2848_, 1);
lean_inc_ref_n(v_binderType_2850_, 2);
v_body_2851_ = lean_ctor_get(v_arg_2848_, 2);
v_binderInfo_2852_ = lean_ctor_get_uint8(v_arg_2848_, sizeof(void*)*3 + 8);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_2850_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_);
v___y_2853_ = _res.v0;
v___y_2854_ = _res.v1;
}
if (v___y_2854_ == 0)
{
uint8_t v___x_2855_; 
v___x_2855_ = lean_unbox(v___y_2853_);
if (v___x_2855_ == 0)
{
lean_object* v___x_2856_; uint8_t v___x_2857_; uint8_t v___x_2858_; uint8_t v_tag_2859_; 
lean_dec_ref(v_binderType_2850_);
lean_dec_ref_known(v_arg_2848_, 3);
lean_dec_ref(v___x_2845_);
v___x_2856_ = lean_alloc_ctor(0, 0, 2);
v___x_2857_ = lean_unbox(v___y_2853_);
lean_ctor_set_uint8(v___x_2856_, 0, v___x_2857_);
v___x_2858_ = lean_unbox(v___y_2853_);
lean_dec(v___y_2853_);
lean_ctor_set_uint8(v___x_2856_, 1, v___x_2858_);
v_tag_2859_ = 0;
struct lean_results_1 _res = {v___x_2856_, v_tag_2859_};
return _res;
}
else
{
lean_object* v___x_2860_; 
lean_dec(v___y_2853_);
lean_inc_ref(v_binderType_2850_);
v___x_2860_ = lean_sym_simp(v_binderType_2850_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_);
if (lean_ptr_tag(v___x_2860_) == 0)
{
lean_object* v_a_2861_; 
v_a_2861_ = lean_ctor_get(v___x_2860_, 0);
lean_inc(v_a_2861_);
lean_dec_ref_known(v___x_2860_, 1);
if (lean_obj_tag(v_a_2861_) == 0)
{
uint8_t v_contextDependent_2862_; lean_object* v___x_2863_; uint8_t v_tag_2864_; 
lean_dec_ref(v_binderType_2850_);
lean_dec_ref_known(v_arg_2848_, 3);
lean_dec_ref(v___x_2845_);
v_contextDependent_2862_ = lean_ctor_get_uint8(v_a_2861_, 1);
lean_dec_ref_known(v_a_2861_, 0);
v___x_2863_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_2862_);
v_tag_2864_ = 0;
struct lean_results_1 _res = {v___x_2863_, v_tag_2864_};
return _res;
}
else
{
lean_object* v_e_x27_2865_; lean_object* v_proof_2866_; uint8_t v_contextDependent_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2885_; 
v_e_x27_2865_ = lean_ctor_get(v_a_2861_, 0);
v_proof_2866_ = lean_ctor_get(v_a_2861_, 1);
v_contextDependent_2867_ = lean_ctor_get_uint8(v_a_2861_, sizeof(void*)*2 + 1);
v_isSharedCheck_2885_ = !lean_is_exclusive(v_a_2861_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2869_ = v_a_2861_;
v_isShared_2870_ = v_isSharedCheck_2885_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_proof_2866_);
lean_inc(v_e_x27_2865_);
lean_dec(v_a_2861_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2885_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v___f_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; 
lean_inc_ref(v_body_2851_);
lean_inc_ref(v_proof_2866_);
lean_inc_ref_n(v_e_x27_2865_, 2);
lean_inc_ref(v_binderType_2850_);
v___f_2871_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simpExistsPropDomain___lam__0___boxed), 15, 4);
lean_closure_set(v___f_2871_, 0, v_binderType_2850_);
lean_closure_set(v___f_2871_, 1, v_e_x27_2865_);
lean_closure_set(v___f_2871_, 2, v_proof_2866_);
lean_closure_set(v___f_2871_, 3, v_body_2851_);
lean_inc(v_binderName_2849_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLocalDeclS___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpForall_x27_simpPropDomain_spec__0___redArg(v_binderName_2849_, v_binderInfo_2852_, v_e_x27_2865_, v___f_2871_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
lean_object* v___y_2874_; uint8_t v___y_2875_; 
lean_inc_ref(v_e_x27_2865_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS_u2082___at___00__private_Lean_Meta_Sym_Simp_Forall_0__Lean_Meta_Sym_Simp_simpArrows_spec__0(v___x_2845_, v_e_x27_2865_, v___y_2872_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
if (v___y_2875_ == 0)
{
lean_object* v___x_2876_; lean_object* v___x_2877_; uint8_t v___x_2878_; lean_object* v___x_2880_; 
v___x_2876_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__5, &l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__5_once, _init_l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__5);
v___x_2877_ = l_Lean_mkApp4(v___x_2876_, v_binderType_2850_, v_e_x27_2865_, v_proof_2866_, v_arg_2848_);
v___x_2878_ = 0;
if (v_isShared_2870_ == 0)
{
lean_ctor_set(v___x_2869_, 1, v___x_2877_);
lean_ctor_set(v___x_2869_, 0, v___y_2874_);
v___x_2880_ = v___x_2869_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v___y_2874_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v___x_2877_);
lean_ctor_set_uint8(v_reuseFailAlloc_2882_, sizeof(void*)*2 + 1, v_contextDependent_2867_);
v___x_2880_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
uint8_t v_tag_2881_; 
lean_ctor_set_uint8(v___x_2880_, sizeof(void*)*2, v___x_2878_);
v_tag_2881_ = 0;
struct lean_results_1 _res = {v___x_2880_, v_tag_2881_};
return _res;
}
}
else
{
uint8_t v_tag_2883_; 
lean_del_object(v___x_2869_);
lean_dec_ref(v_proof_2866_);
lean_dec_ref(v_e_x27_2865_);
lean_dec_ref(v_binderType_2850_);
lean_dec_ref_known(v_arg_2848_, 3);
v_tag_2883_ = 1;
struct lean_results_1 _res = {v___y_2874_, v_tag_2883_};
return _res;
}
}
else
{
uint8_t v_tag_2884_; 
lean_del_object(v___x_2869_);
lean_dec_ref(v_proof_2866_);
lean_dec_ref(v_e_x27_2865_);
lean_dec_ref(v_binderType_2850_);
lean_dec_ref_known(v_arg_2848_, 3);
lean_dec_ref(v___x_2845_);
v_tag_2884_ = 1;
struct lean_results_1 _res = {v___y_2872_, v_tag_2884_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_binderType_2850_);
lean_dec_ref_known(v_arg_2848_, 3);
lean_dec_ref(v___x_2845_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2860_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2860_);
lean_dec_ref(v___x_2860_);
return _res;
}
}
}
else
{
uint8_t v_tag_2886_; 
lean_dec_ref(v_binderType_2850_);
lean_dec_ref_known(v_arg_2848_, 3);
lean_dec_ref(v___x_2845_);
v_tag_2886_ = 1;
struct lean_results_1 _res = {v___y_2853_, v_tag_2886_};
return _res;
}
}
else
{
lean_object* v___x_2887_; uint8_t v_tag_2888_; 
lean_dec_ref(v_arg_2848_);
lean_dec_ref(v___x_2845_);
v___x_2887_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__0));
v_tag_2888_ = 0;
struct lean_results_1 _res = {v___x_2887_, v_tag_2888_};
return _res;
}
}
}
}
v___jp_2838_:
{
lean_object* v___x_2839_; uint8_t v_tag_2840_; 
v___x_2839_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpExistsPropDomain___closed__0));
v_tag_2840_ = 0;
struct lean_results_1 _res = {v___x_2839_, v_tag_2840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpExistsPropDomain___boxed(lean_object* v_e_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_){
_start:
{
lean_object* v_res_2900_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpExistsPropDomain(v_e_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_);
v_res_2900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2900_, 0, _res.v0);
}
lean_dec(v_a_2898_);
lean_dec_ref(v_a_2897_);
lean_dec(v_a_2896_);
lean_dec_ref(v_a_2895_);
lean_dec(v_a_2894_);
lean_dec_ref(v_a_2893_);
lean_dec(v_a_2892_);
lean_dec_ref(v_a_2891_);
lean_dec(v_a_2890_);
lean_dec_ref(v_e_2889_);
return v_res_2900_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpForall(lean_object* v_e_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_){
_start:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; 
v___x_2914_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpForall___closed__0));
v___x_2915_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpForall___closed__1));
return l_Lean_Meta_Sym_Simp_simpForall_x27(v___x_2914_, v___x_2915_, v_e_2903_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpForall___boxed(lean_object* v_e_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_){
_start:
{
lean_object* v_res_2929_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpForall(v_e_2918_, v_a_2919_, v_a_2920_, v_a_2921_, v_a_2922_, v_a_2923_, v_a_2924_, v_a_2925_, v_a_2926_, v_a_2927_);
v_res_2929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2929_, 0, _res.v0);
}
lean_dec(v_a_2927_);
lean_dec_ref(v_a_2926_);
lean_dec(v_a_2925_);
lean_dec_ref(v_a_2924_);
lean_dec(v_a_2923_);
lean_dec_ref(v_a_2922_);
lean_dec(v_a_2921_);
lean_dec_ref(v_a_2920_);
lean_dec(v_a_2919_);
return v_res_2929_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Forall(builtin);
}
#ifdef __cplusplus
}
#endif
